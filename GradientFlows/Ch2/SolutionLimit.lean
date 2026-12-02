module

/- Written by codex. -/

public import GradientFlows.Ch2.EnergyCompactness
public import GradientFlows.Ch2.LimitSetting
public import GradientFlows.Ch2.VariationalLimit

/-!
# Limits of the minimizing movement scheme

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Corollary 3.3.4,
pp. 70–71. Both interpolants, the energies and the speeds converge on the same sequence.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Filter Set Topology EVIPaper.Sec2
open scoped ENNReal Interval

variable {X : Type*} [mX : MetricSpace X]

/-- Conclusions (3.3.8)–(3.3.11) for a sequence of partitions and its discrete solutions.
`e` is the real energy limit and `A` is the nonnegative local weak limit of the speeds.
The positive-time slope estimate uses the exponent in AGS (3.2.16). -/
structure DiscreteSolutionLimit (σ : TopologicalSpace X) (φ : X → EReal) (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (P : ℕ → Partition) (U : ℕ → ℕ → X) (V : ℕ → ℝ → X)
    (u₀ : X) (u : ℝ → X) (e A : ℝ → ℝ) : Prop where
  initial : u 0 = u₀
  step_tendsto : ∀ t, 0 ≤ t → Tendsto (fun n ↦ (P n).interp (U n) t) atTop (@nhds X σ (u t))
  variational_tendsto : ∀ t, 0 ≤ t → Tendsto (fun n ↦ V n t) atTop (@nhds X σ (u t))
  energy_antitone : AntitoneOn e (Ici 0)
  energy_tendsto : ∀ t, 0 ≤ t → Tendsto (fun n ↦ φ ((P n).interp (U n) t)) atTop (𝓝 (e t : EReal))
  energy_ge : ∀ t, 0 ≤ t → φ (u t) ≤ e t
  energy_initial : (e 0 : EReal) = φ u₀
  speed_measurable : Measurable A
  speed_nonneg : ∀ t, 0 ≤ A t
  speed_weak : TendstoWeakLpLoc (ENNReal.ofReal p) (fun n ↦ (P n).speed (U n)) A
  dist_le_integral : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → dist (u s) (u t) ≤ ∫ r in s..t, A r
  ac : ∀ T, IsACp (ENNReal.ofReal p) u (Icc 0 T)
  metricDeriv_le : ∀ᵐ t, 0 ≤ t → metricDeriv u t ≤ ENNReal.ofReal (A t)
  relaxedSlope_le : ∀ t, 0 < t → relaxedSlope σ φ (u t) ≤
    liminf (fun n ↦ ((deGiorgiG φ p (P n) (U n) t ^ (p-1) : ℝ) : EReal)) atTop
  bounded : ∀ T, 0 ≤ T → ∃ R : ℝ, ∀ n, ∀ t ∈ Icc 0 T,
    dist ((P n).interp (U n) t) u₀ ≤ R ∧ dist (V n t) u₀ ≤ R

/-- **AGS Corollary 3.3.4**, sequence form for every real `1 < p`. For any chosen discrete
solutions and normalized variational interpolants, one subsequence has all the limit properties.
Initial data in the effective domain ensure a finite initial energy limit. -/
theorem discreteSolution_limit {σ : TopologicalSpace X} {φ : X → EReal} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : IsCompatibleTopology σ) (hp : 1 < p)
    (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p) (hc : SeqCompactBoundedSublevels σ φ)
    {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X} {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n))
    (hV : ∀ n, IsDeGiorgiInterp φ p (P n) (U n) (V n)) (hV0 : ∀ n, V n 0 = U n 0)
    (hinit : Tendsto (fun n ↦ U n 0) atTop (@nhds X σ u₀))
    (hen : Tendsto (fun n ↦ φ (U n 0)) atTop (𝓝 (φ u₀)))
    (hD : ∃ D : ℝ, ∀ᶠ n in atTop, dist (U n 0) u₀ ≤ D) :
    ∃ (k : ℕ → ℕ) (u : ℝ → X) (e A : ℝ → ℝ), StrictMono k ∧
      DiscreteSolutionLimit σ φ p (P ∘ k) (U ∘ k) (V ∘ k) u₀ u e A := by
  obtain ⟨D, hD⟩ := hD
  let S := (φ u₀).toReal + 1
  have hS : φ u₀ < (S : EReal) := by
    rw [← EReal.coe_toReal (mem_dom.1 hu₀).ne (hco.neverBot u₀)]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
  obtain ⟨k, u, A, hk, hAm, hAnn, hweak, hpt, hd, hac, hder, hb⟩ :=
    exists_subseq_discreteSolution_weakSpeed hσ hp hco hc hmesh hU u₀ S D
      ((hen.eventually_lt_const hS).mono fun _ h ↦ h.le) hD
  obtain ⟨j₀, e, hj₀, heanti, he₀, hege⟩ := exists_subseq_energy_limit (zero_lt_one.trans hp) hls
     (P := P ∘ k) (U := U ∘ k) (fun n ↦ hU (k n)) hpt u₀ S hb
  obtain ⟨τs, us, m, _, hsetting⟩ := exists_deGiorgiSetting_of_lt_tauStar hσ hls hc hp (δ := 0)
    le_rfl (by simpa using hco.tauStar_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmesh.eventually_lt_const (half_pos hsetting.pos))
  let j (n : ℕ) := j₀ (n + N)
  have hj : StrictMono j := hj₀.comp (strictMono_id.add_const N)
  let b := k ∘ j
  have hbm : StrictMono b := hk.comp hj
  have hbmsh := hmesh.comp hbm.tendsto_atTop
  have hsmall (n) : (P (b n)).mesh ≤ τs / 2 :=
    (hN _ ((Nat.le_add_left N n).trans ((hj₀.id_le _).trans (hk.id_le _)))).le
  have heconv (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n ↦ φ ((P (b n)).interp (U (b n)) t))
      atTop (𝓝 (e t : EReal)) := (he₀ t ht).comp (tendsto_add_atTop_nat N)
  have hu (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n ↦ (P (b n)).interp (U (b n)) t) atTop
      (@nhds X σ (u t)) := (hpt t ht).comp hj.tendsto_atTop
  have hzero (n : ℕ) : (P (b n)).interp (U (b n)) 0 = U (b n) 0 := by
    simp [Partition.interp, (P (b n)).index_eq_zero_iff.mpr (show (0:ℝ) ≤ 0 from le_rfl)]
  have hevery (n : ℕ) : φ (U (b n) 0) ≤ S := by
    obtain ⟨R, c, h⟩ := hb 0 le_rfl
    rw [← hzero n]
    exact (h (j n) 0 ⟨le_rfl, le_rfl⟩).2.2
  have hlocal (T : ℝ) (hT : 0 ≤ T) : ∃ R : ℝ, ∀ n, ∀ t ∈ Icc 0 T,
      dist ((P (b n)).interp (U (b n)) t) us ≤ R := by
    obtain ⟨R, c, h⟩ := hb T hT
    exact ⟨R + dist u₀ us, fun n t ht ↦ (dist_triangle _ u₀ us).trans
      (add_le_add (h (j n) t ht).1 le_rfl)⟩
  obtain ⟨hvar, hslope⟩ := deGiorgiInterp_tendsto_and_relaxedSlope hσ hc hsetting
    (P := P ∘ b) (U := U ∘ b) (V := V ∘ b) hbmsh (fun n ↦ hU (b n))
    (fun n ↦ hV (b n)) (fun n ↦ hV0 (b n)) hevery hlocal hu
  have hinitial : u 0 = u₀ := by
    let := σ
    let := hσ.t2
    exact tendsto_nhds_unique_of_forall (hu 0 le_rfl) (hinit.comp hbm.tendsto_atTop) hzero
  have henergy0 : (e 0 : EReal) = φ u₀ :=
    tendsto_nhds_unique_of_forall (heconv 0 le_rfl) (hen.comp hbm.tendsto_atTop)
      (fun n ↦ congrArg φ (hzero n))
  refine ⟨b, u, e, A, hbm, hinitial, hu, hvar, heanti, heconv, hege, henergy0, hAm, hAnn,
    hweak.comp hj.tendsto_atTop, @hd, hac, hder, hslope, ?_⟩
  intro T hT
  obtain ⟨R, c, hR⟩ := hb T hT
  obtain ⟨K, hK⟩ := hsetting.exists_bound_deGiorgiInterp (half_pos hsetting.pos)
    (half_lt_self hsetting.pos) (R + dist u₀ us) S
  refine ⟨max R (K + dist us u₀), fun n t ht ↦ ⟨(hR (j n) t ht).1.trans (le_max_left _ _), ?_⟩⟩
  have hv := hK (hsmall n) (hV (b n)) (hV0 (b n)) (T := T) (fun r hr ↦
    ⟨(dist_triangle _ u₀ us).trans (add_le_add (hR (j n) r hr).1 le_rfl),
      (hR (j n) r hr).2.2⟩) t ht
  exact ((dist_triangle _ us u₀).trans (add_le_add hv le_rfl)).trans (le_max_right _ _)

end GradientFlows
