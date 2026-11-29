module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.ReducedConverse

/-!
# Endpoint slopes in the two-dimensional criterion

Theorem `ex:d2`, with `G(s) = E(s²)/s`. The derivative limits are taken inside the
positive half-line. Extended real values allow an infinite recession slope and a
derivative diverging to minus infinity at zero.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Filter Set Sec2
open scoped Topology

variable {E E₁ E₂ : ℝ → ℝ}

/-- The scalar criterion of Theorem `ex:d2` in terms of the infimum of the derivative.
An infimum of minus infinity precludes every real LMS constant. -/
theorem ex_d2_lms_iff_inf {lam : ℝ} (hE : IsEnergyDensity E)
    (h₁ : ∀ s, 0 < s → HasDerivAt E (E₁ s) s) (h₂ : ∀ s, 0 < s → HasDerivAt E₁ (E₂ s) s) :
    LMSCondition 2 lam E ↔ ConvexOn ℝ (Ioi 0) (Gof2 E) ∧
      ((lam / 2 : ℝ) : EReal) ≤ ⨅ s : Ioi (0 : ℝ), (G1of2 E E₁ s : EReal) := by
  rw [ex_d2_iff_density hE.convexOn hE.map_zero h₁ h₂, le_iInf_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h s
    exact EReal.coe_le_coe_iff.mpr (by linarith [h (s : ℝ) s.property])
  · intro h s hs
    have hle := EReal.coe_le_coe_iff.mp (h ⟨s, hs⟩)
    linarith

/-- A finite lower slope bound gives the greatest real LMS constant even if the upper
slope is infinite. -/
theorem ex_d2_greatest_lms (hE : IsEnergyDensity E) (h₁ : ∀ s, 0 < s → HasDerivAt E (E₁ s) s)
    (h₂ : ∀ s, 0 < s → HasDerivAt E₁ (E₂ s) s) (hc : ConvexOn ℝ (Ioi 0) (Gof2 E))
    (hb : BddBelow (G1of2 E E₁ '' Ioi 0)) :
    IsGreatest {lam : ℝ | LMSCondition 2 lam E} (2 * sInf (G1of2 E E₁ '' Ioi 0)) := by
  constructor
  · apply (ex_d2_iff_density hE.convexOn hE.map_zero h₁ h₂).mpr
    exact ⟨hc, fun s hs ↦ by linarith [csInf_le hb (mem_image_of_mem (G1of2 E E₁) hs)]⟩
  · intro lam hlam
    have hlower := ((ex_d2_iff_density hE.convexOn hE.map_zero h₁ h₂).mp hlam).2
    have hne := (nonempty_Ioi (a := (0 : ℝ))).image (G1of2 E E₁)
    have hle : lam / 2 ≤ sInf (G1of2 E E₁ '' Ioi 0) := by
      apply le_csInf hne
      rintro _ ⟨s, hs, rfl⟩
      linarith [hlower s hs]
    linarith

/-- A differentiable convex function bounded above by a linear function on the
positive half-line has every tangent slope below the slope of that line. -/
private theorem deriv_le_of_linear_upper {G : ℝ → ℝ} {s g L : ℝ} (hs : 0 < s)
    (hc : ConvexOn ℝ (Ioi 0) G) (hg : HasDerivAt G g s) (hb : ∀ t, 0 < t → G t ≤ L * t) :
    g ≤ L := by
  by_contra! h
  obtain ⟨t, ht⟩ := exists_gt (max s ((g * s - G s) / (g - L)))
  have hst := (le_max_left _ _).trans_lt ht
  have hlarge := (div_lt_iff₀ (sub_pos.mpr h)).mp ((le_max_right _ _).trans_lt ht)
  have hsec := hc.le_slope_of_hasDerivAt hs (hs.trans hst) hst hg
  rw [slope_def_field] at hsec
  have htan := (le_div_iff₀ (sub_pos.mpr hst)).mp hsec
  linarith [hb t (hs.trans hst)]

/-- The recession identity in Theorem `ex:d2` holds even before imposing convexity of
`G`. With `q(c) = E(c)/c`, convexity of `E` gives `q(c) ≤ E′(c)`. For a finite
recession slope `L` we also have `E′(c) ≤ L`, so `q(s²) ≤ G′(s) ≤ 2L - q(s²)`. -/
theorem ex_d2_recession_limit (hE : IsEnergyDensity E)
    (h₁ : ∀ s, 0 < s → HasDerivAt E (E₁ s) s) :
    Tendsto (fun s : ℝ ↦ (G1of2 E E₁ s : EReal)) atTop (𝓝 (slopeInf E)) := by
  let q := fun s : ℝ ↦ E (s ^ 2) / s ^ 2
  have hq : Tendsto (fun s : ℝ ↦ (q s : EReal)) atTop (𝓝 (slopeInf E)) :=
    hE.tendsto_quotient_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hlo : ∀ᶠ s : ℝ in atTop, q s ≤ G1of2 E E₁ s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hc := sq_pos_of_pos hs
    have hr := Rq_nonneg_of_convexOn hE.convexOn hE.map_zero h₁ hc
    have ht : q s ≤ E₁ (s ^ 2) := (div_le_iff₀ hc).mpr (by
      simpa only [Rq, sub_nonneg, mul_comm] using hr)
    change q s ≤ 2 * E₁ (s ^ 2) - q s
    linarith
  by_cases htop : slopeInf E = ⊤
  · rw [htop] at hq ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hq tendsto_const_nhds
      (hlo.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h) (Eventually.of_forall fun _ ↦ le_top)
  · let L := (slopeInf E).toReal
    have hcoe : (L : EReal) = slopeInf E := EReal.coe_toReal htop (bot_lt_slopeInf E).ne'
    have hreal : Tendsto q atTop (𝓝 L) := EReal.tendsto_coe.mp (by simpa only [hcoe] using hq)
    have hder {c : ℝ} (hc : 0 < c) : E₁ c ≤ L :=
      deriv_le_of_linear_upper hc (hE.convexOn.subset Ioi_subset_Ici_self (convex_Ioi _))
        (h₁ c hc) (slopeInf_le_coe_iff.mp hcoe.ge)
    have hhi : ∀ᶠ s : ℝ in atTop, G1of2 E E₁ s ≤ 2 * L - q s := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      change 2 * E₁ (s ^ 2) - q s ≤ 2 * L - q s
      linarith [hder (sq_pos_of_pos hs)]
    have hlim : Tendsto (fun s : ℝ ↦ 2 * L - q s) atTop (𝓝 L) := by
      simpa only [show 2 * L - L = L by ring] using
        (tendsto_const_nhds (x := 2 * L)).sub hreal
    rw [← hcoe]
    exact EReal.tendsto_coe.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le' hreal hlim hlo hhi)

private theorem endpoints_of_monotoneOn {Y : Type*} [ConditionallyCompleteLinearOrder Y]
    [TopologicalSpace Y] [OrderTopology Y] {g : ℝ → Y} (hm : MonotoneOn g (Ioi 0))
    (hlo : BddBelow (g '' Ioi 0)) (hhi : BddAbove (g '' Ioi 0)) :
    Tendsto g (𝓝[>] 0) (𝓝 (sInf (g '' Ioi 0))) ∧ Tendsto g atTop (𝓝 (sSup (g '' Ioi 0))) := by
  have hne : (g '' Ioi (0 : ℝ)).Nonempty := (nonempty_Ioi (a := (0 : ℝ))).image g
  rw [tendsto_order, tendsto_order]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hb.trans_le (csInf_le hlo (mem_image_of_mem g hs))
  · intro b hb
    obtain ⟨_, ⟨t, ht, rfl⟩, htb⟩ := exists_lt_of_csInf_lt hne hb
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact (hm hs.1 ht hs.2.le).trans_lt htb
  · intro b hb
    obtain ⟨_, ⟨s, hs, rfl⟩, hbs⟩ := exists_lt_of_lt_csSup hne hb
    filter_upwards [eventually_ge_atTop s] with t ht
    exact hbs.trans_le (hm hs (lt_of_lt_of_le hs ht) ht)
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (le_csSup hhi (mem_image_of_mem g hs)).trans_lt hb

private theorem derivative_mono (h₁ : ∀ s, 0 < s → HasDerivAt E (E₁ s) s)
    (hc : ConvexOn ℝ (Ioi 0) (Gof2 E)) : MonotoneOn (G1of2 E E₁) (Ioi 0) := by
  intro s hs t ht hst
  rw [← (hasDerivAt_Gof2 h₁ hs).deriv, ← (hasDerivAt_Gof2 h₁ ht).deriv]
  exact hc.monotoneOn_deriv (fun _ hz ↦ (hasDerivAt_Gof2 h₁ hz).differentiableAt) hs ht hst

/-- The derivative tends to its extended infimum at zero and to its extended supremum
at infinity. The latter equals the recession slope of `E`, including plus infinity. -/
theorem ex_d2_endpoint_limits (hE : IsEnergyDensity E)
    (h₁ : ∀ s, 0 < s → HasDerivAt E (E₁ s) s) (hc : ConvexOn ℝ (Ioi 0) (Gof2 E)) :
    Tendsto (fun s : ℝ ↦ (G1of2 E E₁ s : EReal)) (𝓝[>] 0)
        (𝓝 (⨅ s : Ioi (0 : ℝ), (G1of2 E E₁ s : EReal))) ∧
      Tendsto (fun s : ℝ ↦ (G1of2 E E₁ s : EReal)) atTop
        (𝓝 (⨆ s : Ioi (0 : ℝ), (G1of2 E E₁ s : EReal))) ∧
      slopeInf E = ⨆ s : Ioi (0 : ℝ), (G1of2 E E₁ s : EReal) := by
  have hm : MonotoneOn (fun s : ℝ ↦ (G1of2 E E₁ s : EReal)) (Ioi 0) :=
    fun _ hs _ ht hst ↦ EReal.coe_le_coe_iff.mpr (derivative_mono h₁ hc hs ht hst)
  obtain ⟨hzero, hinf⟩ := endpoints_of_monotoneOn hm (OrderBot.bddBelow _) (OrderTop.bddAbove _)
  rw [image_eq_range] at hzero hinf
  exact ⟨hzero, hinf, tendsto_nhds_unique (ex_d2_recession_limit hE h₁) hinf⟩

/-- Lipschitz continuity bounds the derivative on the entire positive half-line. -/
theorem G1of2_bdd_of_lipschitzOn (h₁ : ∀ s, 0 < s → HasDerivAt E (E₁ s) s)
    {K : NNReal} (hLip : LipschitzOnWith K (Gof2 E) (Ioi 0)) :
    BddBelow (G1of2 E E₁ '' Ioi 0) ∧ BddAbove (G1of2 E E₁ '' Ioi 0) := by
  have hb {s : ℝ} (hs : 0 < s) : |G1of2 E E₁ s| ≤ (K : ℝ) := by
    simpa only [Real.norm_eq_abs] using
      (hasDerivAt_Gof2 h₁ hs).le_of_lipschitzOn (Ioi_mem_nhds hs) hLip
  refine ⟨⟨-(K : ℝ), ?_⟩, ⟨(K : ℝ), ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (abs_le.mp (hb hs)).1
  · rintro _ ⟨s, hs, rfl⟩
    exact (abs_le.mp (hb hs)).2

/-- The real `sInf` and `sSup` in the measure-level HK and SHK constants are exactly the
finite endpoint limits when `G` is convex and Lipschitz. -/
theorem ex_d2_lipschitz_endpoints (hE : IsEnergyDensity E)
    (h₁ : ∀ s, 0 < s → HasDerivAt E (E₁ s) s) (hc : ConvexOn ℝ (Ioi 0) (Gof2 E))
    {K : NNReal} (hLip : LipschitzOnWith K (Gof2 E) (Ioi 0)) :
    let S := G1of2 E E₁ '' Ioi 0
    Tendsto (G1of2 E E₁) (𝓝[>] 0) (𝓝 (sInf S)) ∧ Tendsto (G1of2 E E₁) atTop (𝓝 (sSup S)) ∧
      slopeInf E = ((sSup S : ℝ) : EReal) := by
  obtain ⟨hlo, hhi⟩ := G1of2_bdd_of_lipschitzOn h₁ hLip
  obtain ⟨hzero, hinf⟩ := endpoints_of_monotoneOn (derivative_mono h₁ hc) hlo hhi
  exact ⟨hzero, hinf, tendsto_nhds_unique (ex_d2_recession_limit hE h₁)
    (EReal.tendsto_coe.mpr hinf)⟩

/-- The attained spherical constant in Theorem `ex:d2` vanishes exactly for
`E(c) = -α √c + β c` on nonnegative densities, with `α ≥ 0`. -/
theorem ex_d2_zero_iff_affine (hE : IsEnergyDensity E) (h₁ : ∀ s, 0 < s → HasDerivAt E (E₁ s) s)
    {K : NNReal} (hLip : LipschitzOnWith K (Gof2 E) (Ioi 0)) :
    let S := G1of2 E E₁ '' Ioi 0
    2 * (sInf S - sSup S) = 0 ↔
      ∃ α β : ℝ, 0 ≤ α ∧ (∀ s, 0 < s → Gof2 E s = β * s - α) ∧
        ∀ c, 0 ≤ c → E c = -α * Real.sqrt c + β * c := by
  intro S
  obtain ⟨hlo, hhi⟩ := G1of2_bdd_of_lipschitzOn h₁ hLip
  constructor
  · intro hzero
    let β := sSup S
    have heq : sInf S = β := by dsimp [β]; linarith
    have hder {s : ℝ} (hs : 0 < s) : G1of2 E E₁ s = β := by
      have hmem : G1of2 E E₁ s ∈ S := mem_image_of_mem _ hs
      exact le_antisymm (le_csSup hhi hmem) (heq ▸ csInf_le hlo hmem)
    have hlin (s : ℝ) : HasDerivAt (fun x : ℝ ↦ β * x) β s := by
      simpa using (hasDerivAt_id s).const_mul β
    obtain ⟨b, hb⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq (convex_Ioi (0 : ℝ)).isPreconnected
      (fun _ hs ↦ (hasDerivAt_Gof2 h₁ hs).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ (hlin s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ((hasDerivAt_Gof2 h₁ hs).deriv.trans (hder hs)).trans (hlin s).deriv.symm)
    have hG {s : ℝ} (hs : 0 < s) : Gof2 E s = β * s + b := hb hs
    have h1 := hG (show (0 : ℝ) < 1 by norm_num)
    have h2 := hG (show (0 : ℝ) < 2 by norm_num)
    norm_num [Gof2] at h1 h2
    have hquot := hE.quotient_mono (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) ≤ 4 by norm_num)
    refine ⟨-b, β, by linarith, fun s hs ↦ by simpa using hG hs, ?_⟩
    intro c hc
    rcases hc.eq_or_lt with h | h
    · subst c
      simp [hE.map_zero]
    · have hroot := hG (Real.sqrt_pos.mpr h)
      rw [Gof2, Real.sq_sqrt h.le, div_eq_iff (Real.sqrt_pos.mpr h).ne'] at hroot
      calc
        E c = (β * Real.sqrt c + b) * Real.sqrt c := hroot
        _ = b * Real.sqrt c + β * (Real.sqrt c) ^ 2 := by ring
        _ = - -b * Real.sqrt c + β * c := by rw [Real.sq_sqrt h.le, neg_neg]
  · rintro ⟨α, β, _, hG, _⟩
    have hder {s : ℝ} (hs : 0 < s) : G1of2 E E₁ s = β := by
      have ha : HasDerivAt (fun t : ℝ ↦ β * t - α) β s := by
        simpa using ((hasDerivAt_id s).const_mul β).sub_const α
      apply (hasDerivAt_Gof2 h₁ hs).unique
      apply ha.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact hG t ht
    have hset : S = {β} := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hder hs
      · rintro rfl
        exact ⟨1, zero_lt_one, hder zero_lt_one⟩
    simp [hset]

/-- Equivalent density-only formulation of the affine exception in Theorem `ex:d2`. -/
theorem ex_d2_zero_iff_sqrt_density (hE : IsEnergyDensity E)
    (h₁ : ∀ s, 0 < s → HasDerivAt E (E₁ s) s)
    {K : NNReal} (hLip : LipschitzOnWith K (Gof2 E) (Ioi 0)) :
    let S := G1of2 E E₁ '' Ioi 0
    2 * (sInf S - sSup S) = 0 ↔
      ∃ α β : ℝ, 0 ≤ α ∧ ∀ c, 0 ≤ c → E c = -α * Real.sqrt c + β * c := by
  constructor
  · intro h
    obtain ⟨α, β, hα, _, hform⟩ := (ex_d2_zero_iff_affine hE h₁ hLip).mp h
    exact ⟨α, β, hα, hform⟩
  · rintro ⟨α, β, hα, hform⟩
    apply (ex_d2_zero_iff_affine hE h₁ hLip).mpr
    refine ⟨α, β, hα, ?_, hform⟩
    intro s hs
    rw [Gof2, hform _ (sq_nonneg s), Real.sqrt_sq hs.le, div_eq_iff hs.ne']
    ring

end EVIPaper.Sec4
