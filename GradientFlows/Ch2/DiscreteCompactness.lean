module

/- Written by codex. -/

public import GradientFlows.Ch2.APrioriBounds
public import GradientFlows.Ch2.CurveCompactness

/-!
# Compactness of minimizing-movement schemes

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Proposition 2.2.3
and Remark 2.2.4, p. 45.
-/

@[expose] public section

namespace GradientFlows

open Filter Set MeasureTheory Topology EVIPaper.Sec2
open scoped ENNReal

/-- Every nonempty family of partitions with mesh infimum zero contains a sequence
whose meshes decrease strictly to zero. -/
theorem Partition.exists_seq_mesh_strictAnti {Λ : Set Partition} (hΛ : Λ.Nonempty)
    (hmesh : sInf (Partition.mesh '' Λ) = 0) :
    ∃ P : ℕ → Partition, (∀ n, P n ∈ Λ) ∧ StrictAnti (fun n ↦ (P n).mesh) ∧
      Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0) := by
  have hne := hΛ.image Partition.mesh
  have hb : BddBelow (Partition.mesh '' Λ) :=
    ⟨0, by rintro _ ⟨P, _, rfl⟩; exact P.mesh_pos.le⟩
  have hglb : IsGLB (Partition.mesh '' Λ) 0 := hmesh ▸ isGLB_csInf hne hb
  have hnot : 0 ∉ Partition.mesh '' Λ := by
    rintro ⟨P, _, hP⟩
    exact P.mesh_pos.ne' hP
  obtain ⟨r, hr, _, hlim, hmem⟩ := hglb.exists_seq_strictAnti_tendsto_of_notMem hnot hne
  choose P hP heq using hmem
  exact ⟨P, hP, by simpa only [heq] using hr, by simpa only [heq] using hlim⟩

/-- In the decreasing-mesh extraction, every selected mesh can be kept below a
prescribed positive threshold. -/
theorem Partition.exists_seq_mesh_strictAnti_lt {Λ : Set Partition} (hΛ : Λ.Nonempty)
    (hmesh : sInf (Partition.mesh '' Λ) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℕ → Partition, (∀ n, P n ∈ Λ ∧ (P n).mesh < δ) ∧ StrictAnti (fun n ↦ (P n).mesh) ∧
      Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0) := by
  obtain ⟨P, hP, hanti, hlim⟩ := Partition.exists_seq_mesh_strictAnti hΛ hmesh
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  have hshift : StrictMono (fun n : ℕ ↦ N + n) := fun _ _ h ↦ Nat.add_lt_add_left h N
  exact ⟨fun n ↦ P (N + n), fun n ↦ ⟨hP _, hN _ (Nat.le_add_right _ _)⟩,
    hanti.comp_strictMono hshift, hlim.comp hshift.tendsto_atTop⟩

variable {X : Type*} [MetricSpace X]

/-- Every level set of the partition index is a half-line or a half-open interval. -/
theorem Partition.measurable_index (P : Partition) : Measurable P.index := by
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
    have h : P.index ⁻¹' {0} = Iic 0 := Set.ext fun s ↦ P.index_eq_zero_iff
    rw [h]
    exact measurableSet_Iic
  | succ n =>
    have h : P.index ⁻¹' {n + 1} = Ioc (P.t n) (P.t (n + 1)) :=
      Set.ext fun s ↦ by simpa using P.index_eq_iff (s := s) (Nat.succ_pos n)
    rw [h]
    exact measurableSet_Ioc

/-- The discrete speed is a nonnegative Borel function on the real line. -/
theorem Partition.measurable_speed (P : Partition) (U : ℕ → X) : Measurable (P.speed U) :=
  (measurable_of_countable fun n : ℕ ↦
    if n = 0 then 0 else dist (U n) (U (n - 1)) / P.step (n - 1)).comp P.measurable_index

theorem Partition.speed_nonneg (P : Partition) (U : ℕ → X) (s : ℝ) : 0 ≤ P.speed U s := by
  unfold Partition.speed
  split
  · exact le_rfl
  · exact div_nonneg dist_nonneg (P.step_pos _).le

/-- The integral of the `p`-th power of the speed up to a node is the weighted sum of
the distances between consecutive iterates. This identity holds for any choice of nodes. -/
theorem Partition.integral_speed_rpow (P : Partition) (U : ℕ → X) {p : ℝ}
    (hp : 0 < p) (n : ℕ) :
    IntervalIntegrable (fun s ↦ P.speed U s ^ p) volume 0 (P.t n) ∧
      (∫ s in 0..P.t n, P.speed U s ^ p) =
        p * ∑ k ∈ Finset.range n, coeffP p (P.step k) * dist (U k) (U (k + 1)) ^ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle := P.t_strictMono.monotone (Nat.le_succ n)
    have heq : EqOn (fun s ↦ P.speed U s ^ p)
        (fun _ ↦ (dist (U (n + 1)) (U n) / P.step n) ^ p) (Ioc (P.t n) (P.t (n + 1))) :=
      fun s hs ↦ by simp only [P.speed_of_mem_Ioc U hs]
    have hint : IntervalIntegrable (fun s ↦ P.speed U s ^ p) volume (P.t n) (P.t (n + 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2 <|
        (integrableOn_const (C := (dist (U (n + 1)) (U n) / P.step n) ^ p)
          measure_Ioc_lt_top.ne).congr_fun heq.symm measurableSet_Ioc
    refine ⟨ih.1.trans hint, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hint, ih.2,
      intervalIntegral.integral_congr_ae (g := fun _ ↦ (dist (U (n + 1)) (U n) / P.step n) ^ p)
        (Eventually.of_forall fun s hs ↦ heq (by rwa [uIoc_of_le hle] at hs)),
      intervalIntegral.integral_const, P.t_succ, add_sub_cancel_left, smul_eq_mul,
      mul_div_rpow_eq (P.step_pos n) dist_nonneg, dist_comm (U (n + 1)), Finset.sum_range_succ]
    simp only [coeffP]
    field_simp

/-- The speed of any piecewise constant scheme belongs to every finite positive
`Lᵖ` on a bounded time interval. -/
theorem Partition.memLp_speed (P : Partition) (U : ℕ → X) {p : ℝ} (hp : 0 < p) (T : ℝ) :
    MemLp (P.speed U) (ENNReal.ofReal p) (volume.restrict (Icc 0 T)) := by
  apply (integrable_norm_rpow_iff (P.measurable_speed U).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).1
  simp only [Real.norm_eq_abs, abs_of_nonneg (P.speed_nonneg U _), ENNReal.toReal_ofReal hp.le]
  have hint := (P.integral_speed_rpow U hp (P.index T)).1
  have hnode := (intervalIntegrable_iff_integrableOn_Ioc_of_le (P.t_nonneg _)).1 hint
  exact ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hnode).mono_set
    (Icc_subset_Icc_right (P.le_t_index T))

/-- Bound the local `Lᵖ` norm by a nodal action estimate; the last partial cell is included
in full on the right. -/
theorem Partition.eLpNorm_speed_le_of_action_le (P : Partition) (U : ℕ → X) {p T B : ℝ}
    (hp : 0 < p) (hB : p * ∑ k ∈ Finset.range (P.index T),
      coeffP p (P.step k) * dist (U k) (U (k + 1)) ^ p ≤ B) :
    eLpNorm (P.speed U) (ENNReal.ofReal p) (volume.restrict (Icc 0 T)) ≤
      ENNReal.ofReal (B ^ p⁻¹) := by
  let n := P.index T
  have hsub : Icc 0 T ⊆ Icc 0 (P.t n) := Icc_subset_Icc_right (P.le_t_index T)
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans ?_
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (P.memLp_speed U hp (P.t n))]
  simp only [Real.norm_eq_abs, abs_of_nonneg (P.speed_nonneg U _), ENNReal.toReal_ofReal hp.le]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (P.t_nonneg n)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow _ _ (inv_nonneg.mpr hp.le)
  · exact intervalIntegral.integral_nonneg (P.t_nonneg n) fun s _ ↦ Real.rpow_nonneg (P.speed_nonneg U s) _
  · exact (P.integral_speed_rpow U hp n).2.le.trans hB

/-- The energies of all nodes of a discrete solution are nonincreasing. -/
theorem IsDiscreteSolution.antitone_energy {φ : X → EReal} {p : ℝ} (hp : 0 < p)
    {P : Partition} {U : ℕ → X} (hU : IsDiscreteSolution φ p P U) :
    Antitone (φ ∘ U) :=
  antitone_nat_of_succ_le fun n ↦ le_of_mem_resolvent (φ := φ) hp (P.step_pos n) (hU n)

/-- Uniform local distance, energy, and speed bounds for Proposition 2.2.3. All constants
depend only on the common initial bounds, the coercivity data, and the time horizon. -/
theorem discreteSolution_uniform_local_bounds {φ : X → EReal} (hnb : NeverBot φ)
    {p τs m : ℝ} (hp : 1 < p) (hτs : 0 < τs) {us : X}
    (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) (S D : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ R c L : ℝ, ∀ {P : Partition} {U : ℕ → X}, IsDiscreteSolution φ p P U →
      φ (U 0) ≤ S → dist (U 0) us ≤ D → P.mesh ≤ 1 → aprioriRate p τs * P.mesh ≤ 1 / 2 →
      (∀ s ∈ Icc 0 T, dist (P.interp U s) us ≤ R ∧
        (c : EReal) ≤ φ (P.interp U s) ∧ φ (P.interp U s) ≤ S) ∧
      eLpNorm (P.speed U) (ENNReal.ofReal p) (volume.restrict (Icc 0 T)) ≤ ENNReal.ofReal L := by
  have hp0 := zero_lt_one.trans hp
  let α := aprioriRate p τs
  have hα : 0 ≤ α := by
    change 0 ≤ 2 * (p - 1) * (2 ^ (1 / (p - 1)) / τs)
    have := sub_pos.mpr hp
    positivity
  let A := max 0 (2 * (2 * D ^ p + p * τs ^ (p - 1) * (S - m)))
  let H := A * Real.exp (2 * α * (T + 1))
  let c := m - coeffP p τs * H
  refine ⟨H ^ p⁻¹, c, (p * (S - c)) ^ p⁻¹, ?_⟩
  intro P U hU hE hD hmesh hrate
  have h0 : U 0 ∈ dom φ := mem_dom.mpr (hE.trans_lt (EReal.coe_lt_top S))
  have hE' : (φ (U 0)).toReal ≤ S := by
    apply EReal.coe_le_coe_iff.mp
    rwa [EReal.coe_toReal (mem_dom.mp h0).ne (hnb _)]
  have hdist (n : ℕ) (ht : P.t n ≤ T + 1) : dist (U n) us ^ p ≤ H := by
    refine (dist_rpow_le_apriori hnb hp hτs hm hrate hU h0 n).trans ?_
    apply mul_le_mul _ _ (Real.exp_pos _).le (le_max_left 0 _)
    · apply le_trans _ (le_max_right 0 _)
      gcongr
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) hα))
  have hc (n : ℕ) (ht : P.t n ≤ T + 1) : c ≤ (φ (U n)).toReal := by
    have h := sub_le_toReal_of_coercive hnb hτs hm (hU.mem_dom hnb h0 n)
    rw [dist_comm us] at h
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (hdist n ht) ?_) m) h
    exact div_nonneg (Real.rpow_nonneg hτs.le _) hp0.le
  have hnode (s : ℝ) (hs : s ∈ Icc 0 T) : P.t (P.index s) ≤ T + 1 :=
    (P.t_index_le_add_mesh hs.1).trans (add_le_add hs.2 hmesh)
  constructor
  · intro s hs
    let n := P.index s
    have ht := hnode s hs
    refine ⟨?_, ?_, ((hU.antitone_energy hp0) (Nat.zero_le n)).trans hE⟩
    · calc dist (U n) us = (dist (U n) us ^ p) ^ p⁻¹ := by
            rw [← Real.rpow_mul dist_nonneg, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
          _ ≤ H ^ p⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) (hdist n ht)
            (inv_nonneg.mpr hp0.le)
    · exact (EReal.coe_le_coe_iff.mpr (hc n ht)).trans_eq
        (EReal.coe_toReal (mem_dom.mp (hU.mem_dom hnb h0 n)).ne (hnb _))
  · apply P.eLpNorm_speed_le_of_action_le U hp0
    apply mul_le_mul_of_nonneg_left _ hp0.le
    have h := discrete_energy_sum hnb hp0 hU h0 (P.index T)
    linarith [hc (P.index T) (hnode T ⟨hT, le_rfl⟩)]

/-- A coercivity witness excludes the value `-∞` everywhere: adding a finite distance
penalty to that value would force the envelope itself to be `-∞`. -/
theorem IsCoercive.neverBot {φ : X → EReal} {p : ℝ} (h : IsCoercive φ p) : NeverBot φ := by
  obtain ⟨τ, _, o, ho⟩ := h
  intro x hx
  have h := ho.trans_le (iInf_le (fun y ↦ mmFunctionalP φ p τ o y) x)
  simp only [mmFunctionalP, hx, EReal.bot_add, lt_self_iff_false] at h

/-- Every sequence with vanishing meshes and eventually bounded initial data admits a
single tail on which the local estimates hold on all bounded time intervals. -/
theorem exists_tail_discreteSolution_local_bounds {φ : X → EReal} {p : ℝ} (hp : 1 < p)
    (hco : IsCoercive φ p) {P : ℕ → Partition} {U : ℕ → ℕ → X}
    (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (u₀ : X) (S D : ℝ)
    (hE : ∀ᶠ n in atTop, φ (U n 0) ≤ S) (hD : ∀ᶠ n in atTop, dist (U n 0) u₀ ≤ D) :
    ∃ N : ℕ, ∀ T : ℝ, 0 ≤ T → ∃ R c L : ℝ,
      (∀ n s, s ∈ Icc 0 T → dist ((P (N + n)).interp (U (N + n)) s) u₀ ≤ R ∧
        (c : EReal) ≤ φ ((P (N + n)).interp (U (N + n)) s) ∧
        φ ((P (N + n)).interp (U (N + n)) s) ≤ S) ∧
      ∀ n, eLpNorm ((P (N + n)).speed (U (N + n))) (ENNReal.ofReal p)
        (volume.restrict (Icc 0 T)) ≤ ENNReal.ofReal L := by
  have hnb := hco.neverBot
  obtain ⟨τs, hτs, us, hbot⟩ := hco
  obtain ⟨m, hm⟩ := exists_coe_le_of_bot_lt hbot
  have hrate : Tendsto (fun n ↦ aprioriRate p τs * (P n).mesh) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmesh.const_mul (aprioriRate p τs)
  obtain ⟨N, hN⟩ := eventually_atTop.1 <| hE.and <| hD.and <|
    (hmesh.eventually_lt_const zero_lt_one).and (hrate.eventually_lt_const
      (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨N, fun T hT ↦ ?_⟩
  obtain ⟨R, c, L, hb⟩ := discreteSolution_uniform_local_bounds hnb hp hτs hm
    S (D + dist u₀ us) hT
  have hbound (n : ℕ) := hb (hU (N + n)) (hN _ (Nat.le_add_right N n)).1
    ((dist_triangle _ u₀ us).trans (add_le_add_left (hN _ (Nat.le_add_right N n)).2.1 _))
    (hN _ (Nat.le_add_right N n)).2.2.1.le (hN _ (Nat.le_add_right N n)).2.2.2.le
  refine ⟨R + dist us u₀, c, L, ?_, fun n ↦ (hbound n).2⟩
  intro n s hs
  obtain ⟨hr, hlo, hhi⟩ := (hbound n).1 s hs
  exact ⟨(dist_triangle _ us u₀).trans (add_le_add_left hr _), hlo, hhi⟩

/-- Under (2.2.8), choose one decreasing-mesh sequence with uniform local bounds on
the iterates, their energies, and the `Lᵖ` norms of the speeds. The centers of the
initial-data bound and of the coercivity witness may differ. -/
theorem exists_seq_discreteSolution_local_bounds {φ : X → EReal} {p : ℝ} (hp : 1 < p)
    (hco : IsCoercive φ p) {Λ : Set Partition} (hΛ : Λ.Nonempty)
    (hmesh : sInf (Partition.mesh '' Λ) = 0) (U : Partition → ℕ → X)
    (hU : ∀ P ∈ Λ, IsDiscreteSolution φ p P (U P)) (u₀ : X) (S D : ℝ)
    (hE : ∀ P ∈ Λ, φ (U P 0) ≤ S) (hD : ∀ P ∈ Λ, dist (U P 0) u₀ ≤ D) :
    ∃ P : ℕ → Partition, (∀ n, P n ∈ Λ) ∧ StrictAnti (fun n ↦ (P n).mesh) ∧
      Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0) ∧
      ∀ T : ℝ, 0 ≤ T → ∃ R c L : ℝ,
        (∀ n s, s ∈ Icc 0 T → dist ((P n).interp (U (P n)) s) u₀ ≤ R ∧
          (c : EReal) ≤ φ ((P n).interp (U (P n)) s) ∧ φ ((P n).interp (U (P n)) s) ≤ S) ∧
        ∀ n, eLpNorm ((P n).speed (U (P n))) (ENNReal.ofReal p) (volume.restrict (Icc 0 T)) ≤
          ENNReal.ofReal L := by
  obtain ⟨P, hP, hanti, hlim⟩ := Partition.exists_seq_mesh_strictAnti hΛ hmesh
  obtain ⟨N, hN⟩ := exists_tail_discreteSolution_local_bounds hp hco hlim
    (fun n ↦ hU (P n) (hP n)) u₀ S D (.of_forall fun n ↦ hE _ (hP n))
    (.of_forall fun n ↦ hD _ (hP n))
  have hshift : StrictMono (fun n : ℕ ↦ N + n) := fun _ _ h ↦ Nat.add_lt_add_left h N
  exact ⟨fun n ↦ P (N + n), fun n ↦ hP _, hanti.comp_strictMono hshift,
    hlim.comp hshift.tendsto_atTop, hN⟩

/-- A sublevel intersected with a metric closed ball is sequentially compact in the
compatible topology under AGS Assumptions 2.1a and 2.1c. -/
theorem isSeqCompact_closedBall_sublevel {σ : TopologicalSpace X} {φ : X → EReal}
    (hσ : IsCompatibleTopology σ) (hls : SeqLSCOnBounded σ φ)
    (hc : SeqCompactBoundedSublevels σ φ) (o : X) (R c : ℝ) :
    @IsSeqCompact X σ {x | dist x o ≤ R ∧ φ x ≤ c} := by
  intro v hv
  have hR : 0 ≤ R := dist_nonneg.trans (hv 0).1
  have hbounded : SeqBounded v := ⟨R + R, fun i j ↦
    (dist_triangle_right _ _ o).trans (add_le_add (hv i).1 (hv j).1)⟩
  obtain ⟨x, k, hk, hlim⟩ := hc hbounded ⟨c, fun n ↦ (hv n).2⟩
  have hsub : SeqBounded (v ∘ k) := by
    obtain ⟨B, hB⟩ := hbounded
    exact ⟨B, fun i j ↦ hB (k i) (k j)⟩
  refine ⟨x, ⟨?_, ?_⟩, k, hk, hlim⟩
  · apply (edist_le_ofReal hR).mp
    refine (hσ.edist_le_liminf hlim (letI := σ; tendsto_const_nhds)).trans ?_
    exact liminf_le_of_frequently_le' <| (Eventually.of_forall fun n ↦
      (edist_le_ofReal hR).mpr (hv (k n)).1).frequently
  · refine (hls hsub hlim).trans ?_
    exact liminf_le_of_frequently_le' <| (Eventually.of_forall fun n ↦ (hv (k n)).2).frequently

/-- In Proposition 2.2.3, convergence of the initial data identifies the time-zero value
of a pointwise limit. Convergence of their energies makes that limit a GMM. -/
theorem isGMM_of_tendsto_discreteSolutions {σ : TopologicalSpace X} (hσ : IsCompatibleTopology σ)
    {φ : X → EReal} {p : ℝ} {u₀ : X} {u : ℝ → X} {P : ℕ → Partition} {U : ℕ → ℕ → X}
    (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n))
    (hinit : Tendsto (fun n ↦ U n 0) atTop (@nhds X σ u₀))
    (he : Tendsto (fun n ↦ φ (U n 0)) atTop (𝓝 (φ u₀)))
    (hd : ∃ C : ℝ, ∀ n, dist (U n 0) u₀ ≤ C)
    (hu : ∀ t, 0 ≤ t → Tendsto (fun n ↦ (P n).interp (U n) t) atTop (@nhds X σ (u t))) :
    u 0 = u₀ ∧ IsGMM σ φ p u₀ u := by
  refine ⟨?_, ⟨P, U, hmesh, hU, he, hd, hu⟩⟩
  let := hσ.t2
  apply tendsto_nhds_unique _ hinit
  simpa only [Partition.interp, fun n ↦ (P n).index_eq_zero_iff.mpr (le_refl 0)] using hu 0 le_rfl

/-- Compactness for a given vanishing-mesh sequence, together with a common local weak
limit of its speeds. The initial bounds may hold only eventually. -/
theorem exists_subseq_discreteSolution_weakSpeed {σ : TopologicalSpace X} {φ : X → EReal}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hσ : IsCompatibleTopology σ) (hp : 1 < p)
    (hco : IsCoercive φ p) (hc : SeqCompactBoundedSublevels σ φ) {P : ℕ → Partition}
    {U : ℕ → ℕ → X} (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (u₀ : X) (S D : ℝ)
    (hE : ∀ᶠ n in atTop, φ (U n 0) ≤ S) (hD : ∀ᶠ n in atTop, dist (U n 0) u₀ ≤ D) :
    ∃ (k : ℕ → ℕ) (u : ℝ → X) (A : ℝ → ℝ), StrictMono k ∧ Measurable A ∧ (∀ t, 0 ≤ A t) ∧
      TendstoWeakLpLoc (ENNReal.ofReal p) (fun n ↦ (P (k n)).speed (U (k n))) A ∧
      (∀ t, 0 ≤ t → Tendsto (fun n ↦ (P (k n)).interp (U (k n)) t) atTop (@nhds X σ (u t))) ∧
      (∀ ⦃s t⦄, 0 ≤ s → s ≤ t → dist (u s) (u t) ≤ ∫ r in s..t, A r) ∧
      (∀ T, IsACp (ENNReal.ofReal p) u (Icc 0 T)) ∧
      (∀ᵐ t, 0 ≤ t → metricDeriv u t ≤ ENNReal.ofReal (A t)) ∧
      ∀ T : ℝ, 0 ≤ T → ∃ R c : ℝ, ∀ n s, s ∈ Icc 0 T →
        dist ((P (k n)).interp (U (k n)) s) u₀ ≤ R ∧
        (c : EReal) ≤ φ ((P (k n)).interp (U (k n)) s) ∧ φ ((P (k n)).interp (U (k n)) s) ≤ S := by
  obtain ⟨N, hN⟩ := exists_tail_discreteSolution_local_bounds hp hco hmesh hU u₀ S D hE hD
  let f (n : ℕ) := N + n
  have hf : StrictMono f := fun _ _ h ↦ Nat.add_lt_add_left h N
  let v (n : ℕ) := (P (f n)).speed (U (f n))
  have hv (m n : ℕ) : MemLp (v n) (ENNReal.ofReal p) (volume.restrict (Icc 0 (m : ℝ))) :=
    (P _).memLp_speed _ (zero_lt_one.trans hp) _
  have hb (m : ℕ) : ∃ R : ℝ, ∀ n, ‖(hv m n).toLp (v n)‖ ≤ R := by
    obtain ⟨_, _, L, _, hL⟩ := hN m m.cast_nonneg
    exact ⟨(ENNReal.ofReal L).toReal, fun n ↦ by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hL n)⟩
  have hp' : 1 < ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hp
  obtain ⟨j, A, hj, hAm, hAnn, hweak⟩ := exists_subseq_nonneg_weakLpLoc hp' ENNReal.ofReal_ne_top
    hv hb (fun n ↦ .of_forall ((P (f n)).speed_nonneg (U (f n))))
  let g := f ∘ j
  have hg : StrictMono g := hf.comp hj
  have hK (t : ℝ) (ht : 0 ≤ t) (b : ℕ → ℕ) (_ : StrictMono b) :
      ∃ x, ∃ l : ℕ → ℕ, StrictMono l ∧
        Tendsto (fun n ↦ (P (g (b (l n)))).interp (U (g (b (l n)))) t) atTop (@nhds X σ x) := by
    obtain ⟨R, _, _, hR, _⟩ := hN t ht
    let w (n : ℕ) := (P (g (b n))).interp (U (g (b n))) t
    have hw (n : ℕ) := hR (j (b n)) t ⟨ht, le_rfl⟩
    have hbd : SeqBounded w := ⟨R + R, fun i l ↦
      (dist_triangle_right _ _ u₀).trans (add_le_add (hw i).1 (hw l).1)⟩
    exact hc hbd ⟨S, fun i ↦ (hw i).2.2⟩
  obtain ⟨l, u, hl, hu, hdist, hac, hder⟩ := exists_curve_of_weak_speed (P := P ∘ g) (U := U ∘ g)
    hσ (hmesh.comp hg.tendsto_atTop) hweak hAnn hK
  refine ⟨g ∘ l, u, A, hg.comp hl, hAm, hAnn, hweak.comp hl.tendsto_atTop, hu,
    hdist, hac, hder, fun T hT ↦ ?_⟩
  obtain ⟨R, c, _, hR, _⟩ := hN T hT
  exact ⟨R, c, fun n ↦ hR (j (l n))⟩

/-- **AGS Proposition 2.2.3 and Remark 2.2.4.** For every real `p > 1`, a family of
variable-step schemes with mesh infimum zero and uniformly bounded initial data admits a
strictly decreasing-mesh sequence converging weakly at every nonnegative time to a locally
`ACᵖ` curve. If the selected initial data and their energies converge to those of `u₀`,
the curve starts at `u₀` and is a generalized minimizing movement. -/
theorem discreteSolution_compactness {σ : TopologicalSpace X} {φ : X → EReal} {p : ℝ}
    (hσ : IsCompatibleTopology σ) (hp : 1 < p) (hco : IsCoercive φ p)
    (hc : SeqCompactBoundedSublevels σ φ) {Λ : Set Partition} (hΛ : Λ.Nonempty)
    (hmesh : sInf (Partition.mesh '' Λ) = 0) (U : Partition → ℕ → X)
    (hU : ∀ P ∈ Λ, IsDiscreteSolution φ p P (U P)) (u₀ : X) (S D : ℝ)
    (hE : ∀ P ∈ Λ, φ (U P 0) ≤ S) (hD : ∀ P ∈ Λ, dist (U P 0) u₀ ≤ D) :
    ∃ (P : ℕ → Partition) (u : ℝ → X), (∀ n, P n ∈ Λ) ∧ StrictAnti (fun n ↦ (P n).mesh) ∧
      Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0) ∧ (∀ T, IsACp (ENNReal.ofReal p) u (Icc 0 T)) ∧
      (∀ t, 0 ≤ t → Tendsto (fun n ↦ (P n).interp (U (P n)) t) atTop (@nhds X σ (u t))) ∧
      (Tendsto (fun n ↦ U (P n) 0) atTop (@nhds X σ u₀) →
        Tendsto (fun n ↦ φ (U (P n) 0)) atTop (𝓝 (φ u₀)) → u 0 = u₀ ∧
        Tendsto u (𝓝[>] 0) (@nhds X UniformSpace.toTopologicalSpace u₀) ∧ IsGMM σ φ p u₀ u) := by
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp'⟩
  obtain ⟨P, hP, hanti, hlim⟩ := Partition.exists_seq_mesh_strictAnti hΛ hmesh
  obtain ⟨k, u, _, hk, _, _, _, hu, _, hac, _⟩ :=
    exists_subseq_discreteSolution_weakSpeed hσ hp hco hc hlim (fun n ↦ hU _ (hP n)) u₀ S D
      (.of_forall fun n ↦ hE _ (hP n)) (.of_forall fun n ↦ hD _ (hP n))
  refine ⟨P ∘ k, u, fun n ↦ hP _, hanti.comp_strictMono hk, hlim.comp hk.tendsto_atTop,
    hac, hu, fun hinit he ↦ ?_⟩
  obtain ⟨hstart, hgmm⟩ := isGMM_of_tendsto_discreteSolutions hσ (hlim.comp hk.tendsto_atTop)
    (fun n ↦ hU _ (hP (k n))) hinit he ⟨D, fun n ↦ hD _ (hP (k n))⟩ hu
  refine ⟨hstart, ?_, hgmm⟩
  rw [← hstart]
  have hcont := (hac 1).continuousOn (inferInstance : OrdConnected (Icc (0 : ℝ) 1)) hp' 0
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  exact hcont.mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self))

/-- Every initial value of finite energy admits a locally `ACᵖ` generalized minimizing
movement under the standing assumptions of AGS Section 2.1. -/
theorem exists_isGMM_of_mem_dom {σ : TopologicalSpace X} {φ : X → EReal} {p : ℝ}
    (hσ : IsCompatibleTopology σ) (hp : 1 < p) (hls : SeqLSCOnBounded σ φ)
    (hco : IsCoercive φ p) (hc : SeqCompactBoundedSublevels σ φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) :
    ∃ u : ℝ → X, u 0 = u₀ ∧ IsGMM σ φ p u₀ u ∧ ∀ T, IsACp (ENNReal.ofReal p) u (Icc 0 T) := by
  have hnb := hco.neverBot
  obtain ⟨τ, hτ, o, ho⟩ := hco
  have hstar : ENNReal.ofReal τ ≤ tauStar φ p :=
    le_iSup_of_le τ (le_iSup_of_le hτ (le_iSup_of_le ⟨o, ho⟩ le_rfl))
  have hpos (n : ℕ) : 0 < τ / (n + 2) := div_pos hτ (by positivity)
  let P (n : ℕ) := Partition.uniform _ (hpos n)
  have hlim : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0) := by
    simp only [P, Partition.uniform_mesh]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsmall (n : ℕ) : ENNReal.ofReal (P n).mesh < tauStar φ p := by
    apply lt_of_lt_of_le _ hstar
    simp only [P, Partition.uniform_mesh, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hpos n).le]
    exact div_lt_self hτ (by linarith [n.cast_nonneg (α := ℝ)])
  choose U hinit hU using fun n ↦ exists_isDiscreteSolution hσ hls hc hp (P n) (hsmall n) u₀
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
  have hE (n : ℕ) : φ (U n 0) ≤ ((φ u₀).toReal : EReal) := by
    rw [hinit n, EReal.coe_toReal (mem_dom.mp hu₀).ne (hnb _)]
  have hD (n : ℕ) : dist (U n 0) u₀ ≤ 0 := by simp [hinit]
  obtain ⟨k, u, _, hk, _, _, _, hpt, _, hac, _⟩ :=
    exists_subseq_discreteSolution_weakSpeed hσ hp ⟨τ, hτ, o, ho⟩ hc hlim hU u₀ _ 0
      (.of_forall hE) (.of_forall hD)
  obtain ⟨hstart, hgmm⟩ := isGMM_of_tendsto_discreteSolutions (U := U ∘ k) hσ
    (hlim.comp hk.tendsto_atTop) (fun n ↦ hU (k n))
    (by simpa only [Function.comp_apply, hinit] using
      (letI := σ; tendsto_const_nhds (f := atTop) (x := u₀)))
    (by simpa only [Function.comp_apply, hinit] using
      (tendsto_const_nhds (f := atTop) (x := φ u₀)))
    ⟨0, fun n ↦ hD (k n)⟩ hpt
  exact ⟨u, hstart, hgmm, hac⟩

end GradientFlows
