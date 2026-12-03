module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch4.Assumption
public import GradientFlows.Ch2.Discrete
public import GradientFlows.Ch2.JointContinuity
public import GradientFlows.Ch2.C1PerturbationExistence

/-!
# AGS Lemma 4.1.1: minimising sequences of `Φ(τ, u; ·)` converge

Formalises `AGS-4.1.1` (pp. 82–83). Setting: `X` a complete metric space, `φ` lower semicontinuous
and never `-∞`, Assumption 4.0.1 for some `λ`, and `0 < τ` with `1 + λτ > 0`.

* `exists_local_lower_bound` : a lower semicontinuous `φ` is bounded below near a point of its
  domain.
* `exists_bot_lt_moreauYosidaP_two` : under Assumption 2.4.5, some `τ' > τ` has a finite
  Moreau–Yosida value; this is the coercivity `τ < τ*(φ)` that the book derives from (4.0.1).
* `dist_sq_le_of_mmFunctional_le` : the parallelogram-type estimate behind the lemma: two points
  whose `Φ(τ, u; ·)` is within `η` of `φ_τ(u)` are within `d² ≤ 16τη/(1 + λτ)` of each other.
* `tendsto_of_limsup_mmFunctionalP_le` : **Lemma 4.1.1.** For `u ∈ cl D(φ)`, every sequence with
  `limsup Φ(τ, u; v_n) ≤ φ_τ(u)` converges, and its limit is the only element of `J_τ[u]`.
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

/-- A lower semicontinuous function is bounded below on a closed ball around a point of its
domain. -/
theorem exists_local_lower_bound {φ : X → EReal} (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {u : X} (hu : u ∈ dom φ) : ∃ r > 0, ∃ m : ℝ, ∀ v : X, dist v u ≤ r → (m : EReal) ≤ φ v := by
  set a := (φ u).toReal
  have hφu : φ u = (a : EReal) := (EReal.coe_toReal (mem_dom.1 hu).ne (hnb u)).symm
  have hlt : ((a - 1 : ℝ) : EReal) < φ u := by rw [hφu]; exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hlsc u _ hlt)
  exact ⟨ε / 2, by positivity, a - 1, fun v hv => (hball (by linarith)).le⟩

/-- Under Assumption 2.4.5 (so also under Assumption 4.0.1), a lower semicontinuous proper `φ` has a
finite Moreau–Yosida value at some step `τ' > τ` whenever `1 + λτ > 0`. This is the coercivity
condition `τ < τ*(φ)` of the book, obtained from Lemma 2.4.8. -/
theorem exists_bot_lt_moreauYosidaP_two {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hD : (dom φ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hτl : 0 < 1 + lam * τ) :
    ∃ τs, τ < τs ∧ ∃ us, ⊥ < moreauYosidaP φ 2 τs us := by
  obtain ⟨us, hus⟩ := hD
  obtain ⟨r, hr, m, hm⟩ := exists_local_lower_bound hlsc hnb hus
  obtain ⟨τs, hττs, hτs, hadm⟩ : ∃ τs, τ < τs ∧ 0 < τs ∧ 0 < 1 + lam * τs := by
    by_cases hlam : 0 ≤ lam
    · exact ⟨2 * τ, by linarith, by linarith, by nlinarith⟩
    · push Not at hlam
      have hpos : 0 < -lam := by linarith
      have hτ' : τ < (-lam)⁻¹ := by
        rw [← one_div, lt_div_iff₀ hpos]; linarith
      have hinv : 0 < (-lam)⁻¹ := inv_pos.2 hpos
      refine ⟨(τ + (-lam)⁻¹) / 2, by linarith, by linarith, ?_⟩
      have h1 : lam * (-lam)⁻¹ = -1 := by
        rw [inv_neg, mul_neg, mul_inv_cancel₀ (by linarith : lam ≠ 0)]
      nlinarith
  exact ⟨τs, hττs, us, hconv.bot_lt_moreauYosidaP_two hnb hus hr hm hτs hadm⟩

/-- `Φ(τ, w; a)` is a real number when `a ∈ D(φ)`. -/
theorem mmFunctionalP_two_eq_coe {φ : X → EReal} (hnb : NeverBot φ) {a : X} (ha : a ∈ dom φ)
    (τ : ℝ) (w : X) :
    mmFunctionalP φ 2 τ w a = (((φ a).toReal + dist w a ^ 2 / (2 * τ) : ℝ) : EReal) := by
  rw [mmFunctionalP_two, mmFunctional, EReal.coe_add, EReal.coe_toReal (mem_dom.1 ha).ne (hnb a)]

/-- Moving the base point: `d(w, a)² ≤ d(u, a)² + d(u, w) (d(u, w) + 2 d(u, a))`. -/
theorem dist_sq_le_dist_sq_add (u w a : X) :
    dist w a ^ 2 ≤ dist u a ^ 2 + dist u w * (dist u w + 2 * dist u a) := by
  have h := dist_triangle w u a
  rw [dist_comm w u] at h
  nlinarith [dist_nonneg (x := w) (y := a), dist_nonneg (x := u) (y := w),
    dist_nonneg (x := u) (y := a)]

section Coercive

variable {φ : X → EReal} {lam τ : ℝ}

/-- The data of coercivity at step `τ`: a real lower bound `m ≤ φ_{τs}(us)` with `τ < τs`, and the
resulting constants of AGS (2.2.6). -/
private theorem coercive_data (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) (hD : (dom φ).Nonempty) (hτ : 0 < τ)
    (hτl : 0 < 1 + lam * τ) :
    ∃ (τs : ℝ) (us : X) (m : ℝ), τ < τs ∧ (m : EReal) ≤ moreauYosidaP φ 2 τs us ∧
      ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : X,
        ((A * dist v u ^ 2 + m - B * dist u us ^ 2 : ℝ) : EReal) ≤ mmFunctionalP φ 2 τ u v := by
  obtain ⟨τs, hττs, us, hus⟩ :=
    exists_bot_lt_moreauYosidaP_two hlsc hnb hconv.hasConvexMMFunctional hD hτ hτl
  obtain ⟨m, hm⟩ := exists_coe_le_of_bot_lt hus
  obtain ⟨A, hA, B, hB, h⟩ := exists_le_mmFunctionalP (p := 2) one_lt_two hτ hττs hm
  refine ⟨τs, us, m, hττs, hm, A, hA, B, hB, fun u v => ?_⟩
  have := h u v
  simp only [Real.rpow_two] at this
  exact this

/-- `φ_τ(u)` is a real number for `u ∈ cl D(φ)`. -/
theorem moreauYosidaP_two_eq_coe (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) (hτ : 0 < τ) (hτl : 0 < 1 + lam * τ) {u : X}
    (hu : u ∈ closure (dom φ)) :
    moreauYosidaP φ 2 τ u = ((moreauYosidaP φ 2 τ u).toReal : EReal) := by
  have hD : (dom φ).Nonempty := (mem_closure_iff_nhds.1 hu) _ univ_mem |>.mono fun x hx => hx.2
  obtain ⟨τs, us, m, -, -, A, hA, B, -, h⟩ := coercive_data hlsc hnb hconv hD hτ hτl
  have hbot : ⊥ < moreauYosidaP φ 2 τ u := by
    refine lt_of_lt_of_le (EReal.bot_lt_coe (m - B * dist u us ^ 2)) (le_iInf fun v => ?_)
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (h u v)
    nlinarith [sq_nonneg (dist v u)]
  obtain ⟨a, ha⟩ := hD
  have htop : moreauYosidaP φ 2 τ u < ⊤ := by
    refine lt_of_le_of_lt (iInf_le _ a) ?_
    rw [mmFunctionalP_two_eq_coe hnb ha]; exact EReal.coe_lt_top _
  exact (EReal.coe_toReal htop.ne hbot.ne').symm

/-- **The key estimate of AGS Lemma 4.1.1.** Let `u ∈ cl D(φ)`, `R ≥ 0` and `η > 0`. If
`a, b` lie within `R` of `u` and `Φ(τ, u; a), Φ(τ, u; b) ≤ φ_τ(u) + η`, then
`(1 + λτ)/(8τ) d²(a, b) ≤ 2η`. -/
theorem dist_sq_le_of_mmFunctional_le (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) (hτ : 0 < τ) (hτl : 0 < 1 + lam * τ) {u : X}
    (hu : u ∈ closure (dom φ)) {R η : ℝ} (hη : 0 < η) {a b : X} (haR : dist u a ≤ R)
    (hbR : dist u b ≤ R)
    (ha : mmFunctionalP φ 2 τ u a ≤ (((moreauYosidaP φ 2 τ u).toReal + η : ℝ) : EReal))
    (hb : mmFunctionalP φ 2 τ u b ≤ (((moreauYosidaP φ 2 τ u).toReal + η : ℝ) : EReal)) :
    (1 / τ + lam) / 8 * dist a b ^ 2 ≤ 2 * η := by
  have hD : (dom φ).Nonempty := (mem_closure_iff_nhds.1 hu) _ univ_mem |>.mono fun x hx => hx.2
  set M := (moreauYosidaP φ 2 τ u).toReal with hM
  -- `a, b ∈ D(φ)`
  have hdom : ∀ c, mmFunctionalP φ 2 τ u c ≤ ((M + η : ℝ) : EReal) → c ∈ dom φ := fun c hc => by
    have : mmFunctionalP φ 2 τ u c < ⊤ := hc.trans_lt (EReal.coe_lt_top _)
    rw [mmFunctionalP_two, mmFunctional, add_coe_lt_top_iff] at this; exact this
  have haD := hdom a ha
  have hbD := hdom b hb
  rw [mmFunctionalP_two_eq_coe hnb haD] at ha
  rw [mmFunctionalP_two_eq_coe hnb hbD] at hb
  have ha' := EReal.coe_le_coe_iff.1 ha
  have hb' := EReal.coe_le_coe_iff.1 hb
  -- continuity of `w ↦ φ_τ(w)` at `u`
  obtain ⟨τs, us, m, hττs, hm, -⟩ := coercive_data hlsc hnb hconv hD hτ hτl
  have hcont : ContinuousAt (fun w => (moreauYosidaP φ 2 τ w).toReal) u := by
    have h := (continuousOn_moreauYosidaP_prod (p := 2) hnb hD one_lt_two hm).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (⟨⟨hτ, hττs⟩, trivial⟩ : (τ, u) ∈ Ioo 0 τs ×ˢ univ))
    exact h.comp (continuous_const.prodMk continuous_id).continuousAt
  -- the error from moving the base point
  set g : X → ℝ := fun w => dist u w * (dist u w + 2 * R) / (2 * τ) + M -
    (moreauYosidaP φ 2 τ w).toReal with hg
  have hgc : ContinuousAt g u := by
    have h1 : Continuous fun w => dist u w * (dist u w + 2 * R) / (2 * τ) := by fun_prop
    exact (h1.continuousAt.add continuousAt_const).sub hcont
  have hg0 : g u = 0 := by simp [hg, hM]
  have hev : ∀ᶠ w in 𝓝 u, g w < η := hgc.eventually (gt_mem_nhds (by rw [hg0]; exact hη))
  obtain ⟨w, hgw, hw⟩ := (hev.and_frequently (mem_closure_iff_frequently.1 hu)).exists
  -- the convexity of `Φ(τ, w; ·)` along a curve from `a` to `b`, at `t = 1/2`
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hconv w hw a haD b hbD
  have hE := hγ τ hτ hτl
  have hFw : ∀ c ∈ dom φ, c ∈ dom (mmFunctional φ τ w) := fun c hc => by
    rw [mem_dom, mmFunctional, add_coe_lt_top_iff]; exact hc
  have hhalf := hE (hγ0 ▸ hFw a haD) (hγ1 ▸ hFw b hbD) (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hγ0, hγ1] at hhalf
  have hwτ := moreauYosidaP_two_eq_coe hlsc hnb hconv hτ hτl (subset_closure hw)
  have hle : moreauYosidaP φ 2 τ w ≤ mmFunctional φ τ w (γ (1 / 2)) := by
    rw [← mmFunctionalP_two]; exact iInf_le _ _
  have hmain := EReal.coe_le_coe_iff.1 ((hwτ ▸ hle).trans hhalf)
  have hFa : (mmFunctional φ τ w a).toReal = (φ a).toReal + dist w a ^ 2 / (2 * τ) := by
    rw [← mmFunctionalP_two, mmFunctionalP_two_eq_coe hnb haD, EReal.toReal_coe]
  have hFb : (mmFunctional φ τ w b).toReal = (φ b).toReal + dist w b ^ 2 / (2 * τ) := by
    rw [← mmFunctionalP_two, mmFunctionalP_two_eq_coe hnb hbD, EReal.toReal_coe]
  rw [hFa, hFb] at hmain
  -- moving the base point from `w` to `u`
  have hwa : dist w a ^ 2 / (2 * τ) ≤
      dist u a ^ 2 / (2 * τ) + dist u w * (dist u w + 2 * R) / (2 * τ) := by
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := dist_sq_le_dist_sq_add u w a
    nlinarith [dist_nonneg (x := u) (y := w)]
  have hwb : dist w b ^ 2 / (2 * τ) ≤
      dist u b ^ 2 / (2 * τ) + dist u w * (dist u w + 2 * R) / (2 * τ) := by
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := dist_sq_le_dist_sq_add u w b
    nlinarith [dist_nonneg (x := u) (y := w)]
  have hgw' : dist u w * (dist u w + 2 * R) / (2 * τ) + M - (moreauYosidaP φ 2 τ w).toReal < η :=
    hgw
  nlinarith

/-- `v ↦ Φ(τ, u; v)` is lower semicontinuous. -/
theorem lowerSemicontinuous_mmFunctionalP_two (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (τ : ℝ) (u : X) : LowerSemicontinuous (mmFunctionalP φ 2 τ u) := by
  have h := lowerSemicontinuous_add_coe hlsc hnb (φ₂ := fun v => dist u v ^ 2 / (2 * τ))
    (by fun_prop)
  convert h using 1
  funext v
  rw [mmFunctionalP_two, mmFunctional]

/-- An extended real below `M + η` for every `η > 0` is below `M`. -/
theorem EReal_le_coe_of_forall_le_add {x : EReal} {M : ℝ}
    (h : ∀ η : ℝ, 0 < η → x ≤ ((M + η : ℝ) : EReal)) : x ≤ (M : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    exact EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun η hη =>
      EReal.coe_le_coe_iff.1 (h η hη))
  | top => exact absurd (h 1 one_pos) (not_le.2 (EReal.coe_lt_top _))

/-- **AGS Lemma 4.1.1.** Let `X` be complete, `φ` lower semicontinuous and never `-∞`, satisfying
Assumption 4.0.1 for `λ`, and let `0 < τ`, `1 + λτ > 0`. For `u ∈ cl D(φ)`, every sequence `(v_n)`
with `limsup Φ(τ, u; v_n) ≤ φ_τ(u)` (4.1.1) converges, and its limit is the unique element of
`J_τ[u]`. -/
theorem tendsto_of_limsup_mmFunctionalP_le [CompleteSpace X] (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam) (hτ : 0 < τ)
    (hτl : 0 < 1 + lam * τ) {u : X} (hu : u ∈ closure (dom φ)) {v : ℕ → X}
    (hv : limsup (fun n => mmFunctionalP φ 2 τ u (v n)) atTop ≤ moreauYosidaP φ 2 τ u) :
    ∃ w, Tendsto v atTop (𝓝 w) ∧ resolvent φ 2 τ u = {w} := by
  have hD : (dom φ).Nonempty := (mem_closure_iff_nhds.1 hu) _ univ_mem |>.mono fun x hx => hx.2
  set M := (moreauYosidaP φ 2 τ u).toReal with hM
  have hMeq : moreauYosidaP φ 2 τ u = (M : EReal) :=
    moreauYosidaP_two_eq_coe hlsc hnb hconv hτ hτl hu
  have hκ : 0 < (1 / τ + lam) / 8 := by
    have : 1 / τ + lam = (1 + lam * τ) / τ := by field_simp
    rw [this]; positivity
  set κ := (1 / τ + lam) / 8 with hκdef
  -- (4.1.1) at level `η`
  have hev : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      mmFunctionalP φ 2 τ u (v n) ≤ ((M + η : ℝ) : EReal) := fun η hη =>
    (eventually_lt_of_limsup_lt (hv.trans_lt (by
      rw [hMeq]; exact EReal.coe_lt_coe_iff.2 (by linarith)))).mono fun _ hn => hn.le
  -- the sequence is eventually bounded
  obtain ⟨τs, us, m, -, -, A, hA, B, -, hcoer⟩ := coercive_data hlsc hnb hconv hD hτ hτl
  set R := (M + 1 - m + B * dist u us ^ 2) / A + 1 with hR
  have hbound : ∀ c : X, mmFunctionalP φ 2 τ u c ≤ ((M + 1 : ℝ) : EReal) → dist u c ≤ R := by
    intro c hc
    have h1 := EReal.coe_le_coe_iff.1 ((hcoer u c).trans hc)
    have h2 : dist c u ^ 2 ≤ (M + 1 - m + B * dist u us ^ 2) / A := by
      rw [le_div_iff₀ hA]; linarith
    rw [dist_comm c u] at h2
    nlinarith [sq_nonneg (dist u c - 1)]
  -- Cauchy
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hη : 0 < κ * ε ^ 2 / 4 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hev _ hη).and (hev 1 one_pos))
    refine ⟨N, fun i hi j hj => ?_⟩
    have hk := dist_sq_le_of_mmFunctional_le hlsc hnb hconv hτ hτl hu hη
      (hbound _ (hN i hi).2) (hbound _ (hN j hj).2) (hN i hi).1 (hN j hj).1
    have hsq : dist (v i) (v j) ^ 2 < ε ^ 2 := by
      by_contra hcon; push Not at hcon; nlinarith
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 hsq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- the limit is a minimiser
  have hwle : mmFunctionalP φ 2 τ u w ≤ (M : EReal) := by
    refine EReal_le_coe_of_forall_le_add fun η hη => ?_
    by_contra hcon
    push Not at hcon
    have h1 := hw.eventually
      (lowerSemicontinuous_mmFunctionalP_two hlsc hnb τ u w _ hcon)
    obtain ⟨n, hn1, hn2⟩ := (h1.and (hev η hη)).exists
    exact absurd hn2 (not_le.2 hn1)
  have hwJ : w ∈ resolvent φ 2 τ u := fun W =>
    hwle.trans (hMeq ▸ (iInf_le (fun V => mmFunctionalP φ 2 τ u V) W))
  refine ⟨w, hw, Set.eq_singleton_iff_unique_mem.2 ⟨hwJ, fun w' hw' => ?_⟩⟩
  -- uniqueness of the minimiser
  have hval : ∀ c ∈ resolvent φ 2 τ u, ∀ η : ℝ, 0 < η →
      mmFunctionalP φ 2 τ u c ≤ ((M + η : ℝ) : EReal) := fun c hc η hη => by
    rw [mmFunctionalP_eq_moreauYosidaP hc, hMeq]; exact EReal.coe_le_coe_iff.2 (by linarith)
  have hsmall : ∀ η : ℝ, 0 < η → κ * dist w' w ^ 2 ≤ 2 * η := fun η hη =>
    dist_sq_le_of_mmFunctional_le hlsc hnb hconv hτ hτl hu hη (le_max_left _ _)
      (le_max_right (dist u w') (dist u w)) (hval w' hw' η hη) (hval w hwJ η hη)
  have h0 : κ * dist w' w ^ 2 ≤ 0 := le_of_forall_pos_le_add fun η hη => by
    have := hsmall (η / 2) (by positivity); linarith
  have : dist w' w ^ 2 ≤ 0 := by nlinarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w') (y := w)])

/-- `w ↦ φ_τ(w)` is continuous (as a real function), for `0 < τ`, `1 + λτ > 0`. -/
theorem continuous_moreauYosidaP_two_toReal (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) (hD : (dom φ).Nonempty) (hτ : 0 < τ)
    (hτl : 0 < 1 + lam * τ) : Continuous fun w => (moreauYosidaP φ 2 τ w).toReal := by
  obtain ⟨τs, us, m, hττs, hm, -⟩ := coercive_data hlsc hnb hconv hD hτ hτl
  refine continuous_iff_continuousAt.2 fun u => ?_
  have h := (continuousOn_moreauYosidaP_prod (p := 2) hnb hD one_lt_two hm).continuousAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds (⟨⟨hτ, hττs⟩, trivial⟩ : (τ, u) ∈ Ioo 0 τs ×ˢ univ))
  exact h.comp (continuous_const.prodMk continuous_id).continuousAt

/-- **AGS Theorem 4.1.2 (i), existence and uniqueness.** For `u ∈ cl D(φ)` the resolvent
`J_τ[u]` is a single point. -/
theorem exists_resolvent_eq_singleton [CompleteSpace X] (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam) (hτ : 0 < τ)
    (hτl : 0 < 1 + lam * τ) {u : X} (hu : u ∈ closure (dom φ)) :
    ∃ w, resolvent φ 2 τ u = {w} := by
  set M := (moreauYosidaP φ 2 τ u).toReal
  have hMeq : moreauYosidaP φ 2 τ u = (M : EReal) :=
    moreauYosidaP_two_eq_coe hlsc hnb hconv hτ hτl hu
  have hex : ∀ n : ℕ, ∃ v, mmFunctionalP φ 2 τ u v < ((M + 1 / (n + 1) : ℝ) : EReal) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hlt : moreauYosidaP φ 2 τ u < ((M + 1 / (n + 1) : ℝ) : EReal) := by
      rw [hMeq]; exact EReal.coe_lt_coe_iff.2 (by linarith)
    exact iInf_lt_iff.1 hlt
  choose v hv using hex
  have hlim : limsup (fun n => mmFunctionalP φ 2 τ u (v n)) atTop ≤ moreauYosidaP φ 2 τ u := by
    rw [hMeq]
    refine EReal_le_coe_of_forall_le_add fun η hη => limsup_le_of_le (by isBoundedDefault) ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine eventually_atTop.2 ⟨N, fun n hn => (hv n).le.trans (EReal.coe_le_coe_iff.2 ?_)⟩
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith
  obtain ⟨w, -, hw⟩ := tendsto_of_limsup_mmFunctionalP_le hlsc hnb hconv hτ hτl hu hlim
  exact ⟨w, hw⟩

/-- **AGS Theorem 4.1.2 (i), continuity of `J_τ`.** If `u_k → u` in `cl D(φ)`, then the
resolvents converge: `J_τ[u_k] → J_τ[u]`. -/
theorem tendsto_resolvent [CompleteSpace X] (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) (hτ : 0 < τ) (hτl : 0 < 1 + lam * τ)
    {u : X} (hu : u ∈ closure (dom φ)) {uk : ℕ → X} (huk : Tendsto uk atTop (𝓝 u))
    {wk : ℕ → X} (hwk : ∀ k, wk k ∈ resolvent φ 2 τ (uk k)) {w : X}
    (hw : w ∈ resolvent φ 2 τ u) : Tendsto wk atTop (𝓝 w) := by
  have hD : (dom φ).Nonempty := (mem_closure_iff_nhds.1 hu) _ univ_mem |>.mono fun x hx => hx.2
  have hcont := continuous_moreauYosidaP_two_toReal hlsc hnb hconv hD hτ hτl
  set M := (moreauYosidaP φ 2 τ u).toReal
  have hMeq : moreauYosidaP φ 2 τ u = (M : EReal) :=
    moreauYosidaP_two_eq_coe hlsc hnb hconv hτ hτl hu
  set Mk := fun k => (moreauYosidaP φ 2 τ (uk k)).toReal
  have hMk : Tendsto Mk atTop (𝓝 M) := (hcont.tendsto u).comp huk
  -- `Φ(τ, u_k; w_k) = φ_τ(u_k)`, a real number
  have hFk : ∀ k, mmFunctionalP φ 2 τ (uk k) (wk k) = (Mk k : EReal) := fun k => by
    rw [mmFunctionalP_eq_moreauYosidaP (hwk k)]
    -- `φ_τ(u_k)` is finite: it is `≤ φ_τ` along the convergent sequence; use the lower bound
    obtain ⟨τs, us, m, -, -, A, hA, B, -, hcoer⟩ := coercive_data hlsc hnb hconv hD hτ hτl
    have hbot : ⊥ < moreauYosidaP φ 2 τ (uk k) := by
      refine lt_of_lt_of_le (EReal.bot_lt_coe (m - B * dist (uk k) us ^ 2)) (le_iInf fun v => ?_)
      refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hcoer (uk k) v)
      nlinarith [sq_nonneg (dist v (uk k))]
    obtain ⟨a, ha⟩ := hD
    have htop : moreauYosidaP φ 2 τ (uk k) < ⊤ := by
      refine lt_of_le_of_lt (iInf_le _ a) ?_
      rw [mmFunctionalP_two_eq_coe hnb ha]; exact EReal.coe_lt_top _
    exact (EReal.coe_toReal htop.ne hbot.ne').symm
  have hwkD : ∀ k, wk k ∈ dom φ := fun k => by
    have : mmFunctionalP φ 2 τ (uk k) (wk k) < ⊤ := by rw [hFk k]; exact EReal.coe_lt_top _
    rw [mmFunctionalP_two, mmFunctional, add_coe_lt_top_iff] at this; exact this
  -- `d(u_k, w_k)` is bounded
  obtain ⟨τs, us, m, -, -, A, hA, B, hB, hcoer⟩ := coercive_data hlsc hnb hconv hD hτ hτl
  obtain ⟨C1, hC1⟩ := hMk.bddAbove_range
  have hdus : Tendsto (fun k => dist (uk k) us) atTop (𝓝 (dist u us)) :=
    (continuous_id.dist continuous_const).tendsto u |>.comp huk
  obtain ⟨C2, hC2⟩ := hdus.bddAbove_range
  set R := (C1 - m + B * C2 ^ 2) / A + 1 with hR
  have hdk : ∀ k, dist (uk k) (wk k) ≤ R := by
    intro k
    have h1 := EReal.coe_le_coe_iff.1 ((hcoer (uk k) (wk k)).trans (hFk k).le)
    have hM1 : Mk k ≤ C1 := hC1 ⟨k, rfl⟩
    have hd2 : dist (uk k) us ≤ C2 := hC2 ⟨k, rfl⟩
    have hBd : B * dist (uk k) us ^ 2 ≤ B * C2 ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd2 2) hB
    have h2 : dist (wk k) (uk k) ^ 2 ≤ (C1 - m + B * C2 ^ 2) / A := by
      rw [le_div_iff₀ hA]; nlinarith
    rw [dist_comm] at h2
    nlinarith [sq_nonneg (dist (uk k) (wk k) - 1)]
  -- `limsup Φ(τ, u; w_k) ≤ φ_τ(u)`
  have herr : Tendsto (fun k => Mk k + dist (uk k) u * (dist (uk k) u + 2 * R) / (2 * τ))
      atTop (𝓝 (M + dist u u * (dist u u + 2 * R) / (2 * τ))) := by
    have hd : Tendsto (fun k => dist (uk k) u) atTop (𝓝 (dist u u)) :=
      (continuous_id.dist continuous_const).tendsto u |>.comp huk
    exact hMk.add (((hd.mul (hd.add tendsto_const_nhds))).div_const _)
  simp only [dist_self, zero_mul, zero_div, add_zero] at herr
  have hlim : limsup (fun k => mmFunctionalP φ 2 τ u (wk k)) atTop ≤ moreauYosidaP φ 2 τ u := by
    rw [hMeq]
    refine EReal_le_coe_of_forall_le_add fun η hη => limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [herr.eventually (gt_mem_nhds (show M < M + η by linarith))] with k hk
    rw [mmFunctionalP_two_eq_coe hnb (hwkD k)]
    refine EReal.coe_le_coe_iff.2 (le_trans ?_ hk.le)
    have hFk' := hFk k
    rw [mmFunctionalP_two_eq_coe hnb (hwkD k)] at hFk'
    have hFk'' := EReal.coe_injective hFk'
    have hmove := dist_sq_le_dist_sq_add (uk k) u (wk k)
    have hmove' : dist u (wk k) ^ 2 ≤ dist (uk k) (wk k) ^ 2 +
        dist (uk k) u * (dist (uk k) u + 2 * R) := by
      nlinarith [hdk k, dist_nonneg (x := uk k) (y := u)]
    have : dist u (wk k) ^ 2 / (2 * τ) ≤ dist (uk k) (wk k) ^ 2 / (2 * τ) +
        dist (uk k) u * (dist (uk k) u + 2 * R) / (2 * τ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hmove' (by positivity)
    linarith
  obtain ⟨w', hw', hJ⟩ := tendsto_of_limsup_mmFunctionalP_le hlsc hnb hconv hτ hτl hu hlim
  have : w = w' := by rw [hJ] at hw; exact hw
  rw [this]; exact hw'

/-- **AGS (4.1.2) for `u ∈ D(φ)`.** If `u_τ ∈ J_τ[u]`, then for every `v ∈ D(φ)`
`d²(u_τ, v)/(2τ) − d²(u, v)/(2τ) + (λ/2) d²(u_τ, v) ≤ φ(v) − φ_τ(u)`. Completeness is not needed. -/
theorem resolvent_variational_ineq_of_mem_dom (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) (hτ : 0 < τ) (hτl : 0 < 1 + lam * τ) {u uτ v : X}
    (hu : u ∈ dom φ) (huτ : uτ ∈ resolvent φ 2 τ u) (hv : v ∈ dom φ) :
    dist uτ v ^ 2 / (2 * τ) - dist u v ^ 2 / (2 * τ) + lam / 2 * dist uτ v ^ 2 ≤
      (φ v).toReal - (moreauYosidaP φ 2 τ u).toReal := by
  set M := (moreauYosidaP φ 2 τ u).toReal with hM
  have hMeq : moreauYosidaP φ 2 τ u = (M : EReal) :=
    moreauYosidaP_two_eq_coe hlsc hnb hconv hτ hτl (subset_closure hu)
  have hFτ : mmFunctionalP φ 2 τ u uτ = (M : EReal) := by
    rw [mmFunctionalP_eq_moreauYosidaP huτ, hMeq]
  have huτD : uτ ∈ dom φ := by
    have : mmFunctionalP φ 2 τ u uτ < ⊤ := by rw [hFτ]; exact EReal.coe_lt_top _
    rw [mmFunctionalP_two, mmFunctional, add_coe_lt_top_iff] at this; exact this
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hconv u hu uτ huτD v hv
  have hE := hγ τ hτ hτl
  have hFw : ∀ c ∈ dom φ, c ∈ dom (mmFunctional φ τ u) := fun c hc => by
    rw [mem_dom, mmFunctional, add_coe_lt_top_iff]; exact hc
  have hF0 : (mmFunctional φ τ u uτ).toReal = M := by
    rw [← mmFunctionalP_two, hFτ, EReal.toReal_coe]
  have hF1 : (mmFunctional φ τ u v).toReal = (φ v).toReal + dist u v ^ 2 / (2 * τ) := by
    rw [← mmFunctionalP_two, mmFunctionalP_two_eq_coe hnb hv, EReal.toReal_coe]
  set c := (1 / τ + lam) / 2 with hc
  have hc0 : 0 ≤ c := by
    have : 1 / τ + lam = (1 + lam * τ) / τ := by field_simp
    rw [hc, this]; positivity
  set D := dist uτ v ^ 2 with hDdef
  set Fv := (φ v).toReal + dist u v ^ 2 / (2 * τ) with hFv
  -- for `t ∈ (0, 1]`: `M − Φ(v) + c (1 − t) D ≤ 0`
  have hstep : ∀ t ∈ Ioc (0 : ℝ) 1, M - Fv + c * (1 - t) * D ≤ 0 := by
    intro t ht
    have h1 := hE (hγ0 ▸ hFw uτ huτD) (hγ1 ▸ hFw v hv) t ⟨ht.1.le, ht.2⟩
    rw [hγ0, hγ1, hF0, hF1] at h1
    have hle : moreauYosidaP φ 2 τ u ≤ mmFunctional φ τ u (γ t) := by
      rw [← mmFunctionalP_two]; exact iInf_le _ _
    have h2 := EReal.coe_le_coe_iff.1 ((hMeq ▸ hle).trans h1)
    have h3 : t * (M - Fv + c * (1 - t) * D) ≤ 0 := by rw [hc, hDdef, hFv]; nlinarith
    by_contra hcon; push Not at hcon
    exact absurd h3 (not_le.2 (mul_pos ht.1 hcon))
  have hfinal : M - Fv + c * D ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hD0 : 0 ≤ D := sq_nonneg _
    set t := min 1 (ε / (c * D + 1)) with ht
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htε : t * (c * D) ≤ ε := by
      have : t ≤ ε / (c * D + 1) := min_le_right _ _
      have h' : t * (c * D + 1) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at this
      nlinarith [mul_nonneg hc0 hD0]
    have := hstep t ⟨ht0, ht1⟩
    nlinarith
  have hcD : c * D = D / (2 * τ) + lam / 2 * D := by rw [hc]; field_simp
  rw [hcD, hFv] at hfinal
  linarith

/-- **AGS Theorem 4.1.2 (ii), (4.1.2).** If `u ∈ cl D(φ)` and `u_τ ∈ J_τ[u]`, then for every
`v ∈ D(φ)`, `d²(u_τ, v)/(2τ) − d²(u, v)/(2τ) + (λ/2) d²(u_τ, v) ≤ φ(v) − φ_τ(u)`. -/
theorem resolvent_variational_ineq [CompleteSpace X] (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam) (hτ : 0 < τ)
    (hτl : 0 < 1 + lam * τ) {u uτ v : X} (hu : u ∈ closure (dom φ))
    (huτ : uτ ∈ resolvent φ 2 τ u) (hv : v ∈ dom φ) :
    dist uτ v ^ 2 / (2 * τ) - dist u v ^ 2 / (2 * τ) + lam / 2 * dist uτ v ^ 2 ≤
      (φ v).toReal - (moreauYosidaP φ 2 τ u).toReal := by
  have hD : (dom φ).Nonempty := ⟨v, hv⟩
  obtain ⟨uk, hukD, huk⟩ := mem_closure_iff_seq_limit.1 hu
  have hJ : ∀ k, ∃ w, w ∈ resolvent φ 2 τ (uk k) := fun k => by
    obtain ⟨w, hw⟩ := exists_resolvent_eq_singleton hlsc hnb hconv hτ hτl
      (subset_closure (hukD k))
    exact ⟨w, hw ▸ rfl⟩
  choose wk hwk using hJ
  have hwlim := tendsto_resolvent hlsc hnb hconv hτ hτl hu huk hwk huτ
  have hcont := continuous_moreauYosidaP_two_toReal hlsc hnb hconv hD hτ hτl
  have hL : Tendsto (fun k => dist (wk k) v ^ 2 / (2 * τ) - dist (uk k) v ^ 2 / (2 * τ) +
      lam / 2 * dist (wk k) v ^ 2) atTop
      (𝓝 (dist uτ v ^ 2 / (2 * τ) - dist u v ^ 2 / (2 * τ) + lam / 2 * dist uτ v ^ 2)) := by
    have h1 : Tendsto (fun k => dist (wk k) v) atTop (𝓝 (dist uτ v)) :=
      (continuous_id.dist continuous_const).tendsto uτ |>.comp hwlim
    have h2 : Tendsto (fun k => dist (uk k) v) atTop (𝓝 (dist u v)) :=
      (continuous_id.dist continuous_const).tendsto u |>.comp huk
    exact (((h1.pow 2).div_const _).sub ((h2.pow 2).div_const _)).add ((h1.pow 2).const_mul _)
  have hR : Tendsto (fun k => (φ v).toReal - (moreauYosidaP φ 2 τ (uk k)).toReal) atTop
      (𝓝 ((φ v).toReal - (moreauYosidaP φ 2 τ u).toReal)) :=
    tendsto_const_nhds.sub ((hcont.tendsto u).comp huk)
  exact le_of_tendsto_of_tendsto' hL hR fun k =>
    resolvent_variational_ineq_of_mem_dom hlsc hnb hconv hτ hτl (hukD k) (hwk k) hv

/-- The points of a discrete solution after the first lie in `D(φ)`, and all lie in `cl D(φ)`,
when the initial point lies in `cl D(φ)` and every step is admissible. -/
theorem IsDiscreteSolution.mem_closure_dom {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ closure (dom φ)) : ∀ n, U n ∈ closure (dom φ) ∧ U (n + 1) ∈ dom φ := by
  intro n
  induction n with
  | zero =>
    refine ⟨hU0, ?_⟩
    have h := moreauYosidaP_two_eq_coe hlsc hnb hconv (P.step_pos 0) (hP 0) hU0
    have : mmFunctionalP φ 2 (P.step 0) (U 0) (U 1) < ⊤ := by
      rw [mmFunctionalP_eq_moreauYosidaP (hU 0), h]; exact EReal.coe_lt_top _
    rw [mmFunctionalP_two, mmFunctional, add_coe_lt_top_iff] at this; exact this
  | succ n ih =>
    have hc : U (n + 1) ∈ closure (dom φ) := subset_closure ih.2
    refine ⟨hc, ?_⟩
    have h := moreauYosidaP_two_eq_coe hlsc hnb hconv (P.step_pos (n + 1)) (hP (n + 1)) hc
    have : mmFunctionalP φ 2 (P.step (n + 1)) (U (n + 1)) (U (n + 2)) < ⊤ := by
      rw [mmFunctionalP_eq_moreauYosidaP (hU (n + 1)), h]; exact EReal.coe_lt_top _
    rw [mmFunctionalP_two, mmFunctional, add_coe_lt_top_iff] at this; exact this

/-- **AGS Corollary 4.1.3, (4.1.3).** Every discrete solution with `U⁰ ∈ cl D(φ)` on a partition
whose steps satisfy `1 + λτ_n > 0` satisfies, for every `V ∈ D(φ)` and every step,
`(d²(Uⁿ⁺¹, V) − d²(Uⁿ, V))/(2τ) + (λ/2) d²(Uⁿ⁺¹, V) ≤ φ(V) − φ(Uⁿ⁺¹) − d²(Uⁿ⁺¹, Uⁿ)/(2τ)` with
`τ` the step from `Uⁿ` to `Uⁿ⁺¹`. -/
theorem IsDiscreteSolution.variational_ineq [CompleteSpace X] {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ closure (dom φ)) (n : ℕ) {V : X} (hV : V ∈ dom φ) :
    (dist (U (n + 1)) V ^ 2 - dist (U n) V ^ 2) / (2 * P.step n) +
        lam / 2 * dist (U (n + 1)) V ^ 2 ≤
      (φ V).toReal - (φ (U (n + 1))).toReal - dist (U (n + 1)) (U n) ^ 2 / (2 * P.step n) := by
  obtain ⟨hc, hd⟩ := IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU hU0 n
  have h := resolvent_variational_ineq hlsc hnb hconv (P.step_pos n) (hP n) hc (hU n) hV
  have hM : (moreauYosidaP φ 2 (P.step n) (U n)).toReal =
      (φ (U (n + 1))).toReal + dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n) := by
    rw [← mmFunctionalP_eq_moreauYosidaP (hU n), mmFunctionalP_two_eq_coe hnb hd, EReal.toReal_coe]
  rw [hM, dist_comm (U n) (U (n + 1))] at h
  rw [sub_div]
  linarith

end Coercive

end GradientFlows
