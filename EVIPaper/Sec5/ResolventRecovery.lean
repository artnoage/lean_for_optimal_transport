module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.Scheme

/-! Author: codex. The variational regularisation in Lemma 5.22. -/

@[expose] public section
namespace EVIPaper.Sec5

open EVIPaper.Sec2 Set Filter Topology

variable {X : Type*} [MetricSpace X] {φ : X → EReal}

/-- The one-step functional is lower semicontinuous whenever the energy is. -/
theorem lowerSemicontinuous_mmFunctional (hφ : LowerSemicontinuous φ) (τ : ℝ) (y : X) :
    LowerSemicontinuous (mmFunctional φ τ y) := by
  have hcost : Continuous (fun z : X ↦ dist y z ^ 2 / (2 * τ)) :=
    ((continuous_const.dist continuous_id).pow 2).div_const _
  exact hφ.add' (continuous_coe_real_ereal.comp hcost).lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- On a compact metric space the exact step exists, also at starting points of infinite energy. -/
theorem exists_mmStep_of_compact [CompactSpace X] (hφ : LowerSemicontinuous φ) (τ : ℝ) (y : X) :
    ∃ z, IsMMStep φ τ y z := by
  obtain ⟨z, _, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨y, Set.mem_univ y⟩
    isCompact_univ ((lowerSemicontinuous_mmFunctional hφ τ y).lowerSemicontinuousOn univ)
  exact ⟨z, fun v ↦ hmin (Set.mem_univ v)⟩

/-- A fixed longer step bounds the displacement of any sufficiently short step from
the same point. The energy can be unbounded below on the whole space. -/
theorem mmStep_dist_sq_le_of_longer_step (hbot : NeverBot φ) {y w z : X} (hy : y ∈ dom φ)
    {s t : ℝ} (ht : 0 < t) (hts : 2 * t ≤ s) (hw : IsMMStep φ s y w)
    (hz : IsMMStep φ t y z) :
    dist y z ^ 2 ≤ 4 * t * ((φ y).toReal - (φ w).toReal) := by
  have hs : 0 < s := by linarith
  have hfin := hz.mem_dom ht hy
  have hmin : (φ z).toReal + dist y z ^ 2 / (2 * t) ≤ (φ y).toReal := by
    simpa using hz.toReal_le hbot hfin hy
  have hlong := hw.toReal_le hbot (hw.mem_dom hs hy) hfin
  have hcost : 0 ≤ dist y w ^ 2 / (2 * s) := by positivity
  have hscale : dist y z ^ 2 / (2 * s) ≤ dist y z ^ 2 / (4 * t) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hhalf : dist y z ^ 2 / (2 * t) = 2 * (dist y z ^ 2 / (4 * t)) := by ring
  have hbound : dist y z ^ 2 / (4 * t) ≤ (φ y).toReal - (φ w).toReal := by
    linarith only [hmin, hlong, hcost, hscale, hhalf]
  simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < 4 * t)).mp hbound

/-- An invariant property of short exact steps can be combined with arbitrarily small
displacement and finite descending slope. The energy stays below its initial value. -/
theorem exists_close_finiteSlope_step (hbot : NeverBot φ) {y : X} (hy : y ∈ dom φ)
    {s : ℝ} (hs : 0 < s) {Good : X → Prop}
    (hex : ∀ t, 0 < t → t ≤ s → ∃ z, IsMMStep φ t y z ∧ Good z) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, Good z ∧ metricSlope φ z < ⊤ ∧ dist z y < ε ∧ φ z ≤ φ y := by
  obtain ⟨w, hw, _⟩ := hex s hs le_rfl
  let D := max 0 ((φ y).toReal - (φ w).toReal) + 1
  have hD : 0 < D := by dsimp [D]; linarith [le_max_left (0 : ℝ) ((φ y).toReal - (φ w).toReal)]
  let t := min (s / 2) (ε ^ 2 / (8 * D))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hts : 2 * t ≤ s := by linarith [min_le_left (s / 2) (ε ^ 2 / (8 * D))]
  obtain ⟨z, hz, hgood⟩ := hex t ht (by linarith)
  refine ⟨z, hgood, (cp_euler_slope_step hbot ht hz hy).trans_lt (EReal.coe_lt_top _),
    ?_, hz.energy_le ht⟩
  have hgap : (φ y).toReal - (φ w).toReal ≤ D := by
    dsimp [D]; linarith [le_max_right (0 : ℝ) ((φ y).toReal - (φ w).toReal)]
  have hbound := (mmStep_dist_sq_le_of_longer_step hbot hy ht hts hw hz).trans
    (mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 4 * t))
  have hsmall := (le_div_iff₀ (by positivity : 0 < 8 * D)).mp
    (min_le_right (s / 2) (ε ^ 2 / (8 * D)))
  rw [dist_comm]
  change t * (8 * D) ≤ ε ^ 2 at hsmall
  nlinarith only [hbound, hsmall, dist_nonneg (x := y) (y := z), hε, sq_pos_of_pos hε]

/-- If the displacement from a prepared sequence tends to zero and the energies only
decrease, the new sequence has the same metric and energy limits. -/
theorem tendsto_metric_energy_of_close_below (hlsc : LowerSemicontinuous φ)
    {x : X} {y z : ℕ → X} (hy : Tendsto y atTop (𝓝 x))
    (hφy : Tendsto (fun n ↦ φ (y n)) atTop (𝓝 (φ x)))
    (hd : Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 0))
    (he : ∀ n, φ (z n) ≤ φ (y n)) :
    Tendsto z atTop (𝓝 x) ∧ Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ x)) := by
  have hz : Tendsto z atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle (z n) (y n) x) ?_
    simpa only [zero_add] using hd.add (tendsto_iff_dist_tendsto_zero.mp hy)
  refine ⟨hz, tendsto_order.mpr ⟨fun a ha ↦ hz.eventually (hlsc x a ha), ?_⟩⟩
  intro b hb
  filter_upwards [(tendsto_order.mp hφy).2 b hb] with n hn
  exact (he n).trans_lt hn

/-- Diagonal regularisation of an energy-converging sequence. Each approximant may have
its own admissible upper time step and its own invariant property. -/
theorem finiteSlope_recovery_of_bounded_steps (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {x : X} {y : ℕ → X} (hy : ∀ n, y n ∈ dom φ) (hyx : Tendsto y atTop (𝓝 x))
    (hφy : Tendsto (fun n ↦ φ (y n)) atTop (𝓝 (φ x))) {Good : ℕ → X → Prop}
    (hex : ∀ n, ∃ s : ℝ, 0 < s ∧ ∀ t, 0 < t → t ≤ s →
      ∃ z, IsMMStep φ t (y n) z ∧ Good n z) :
    ∃ z : ℕ → X, (∀ n, Good n (z n) ∧ metricSlope φ (z n) < ⊤ ∧ φ (z n) ≤ φ (y n)) ∧
      Tendsto z atTop (𝓝 x) ∧ Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ x)) := by
  have hnear (n : ℕ) : ∃ z, Good n z ∧ metricSlope φ z < ⊤ ∧
      dist z (y n) < 1 / ((n : ℝ) + 1) ∧ φ z ≤ φ (y n) := by
    obtain ⟨s, hs, h⟩ := hex n
    exact exists_close_finiteSlope_step hbot (hy n) hs h (by positivity)
  choose z hgood hslope hdist henergy using hnear
  have hd := squeeze_zero (fun n ↦ dist_nonneg (x := z n) (y := y n))
    (fun n ↦ (hdist n).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨z, fun n ↦ ⟨hgood n, hslope n, henergy n⟩,
    tendsto_metric_energy_of_close_below hlsc hyx hφy hd henergy⟩

end EVIPaper.Sec5
