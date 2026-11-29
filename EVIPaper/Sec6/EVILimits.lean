module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Energy
public import EVIPaper.Sec2.MS.Flow
public import EVIPaper.Sec5.Comparison
public import EVIPaper.Sec5.Generation

/-!
# Section 6.4, tools: restricted functionals and limits of EVI solutions

Paper: `sec-hk-unbdd.tex`, proof of Theorem `hk:main`, and Lemma `prelim:normalise` ("EVI on
`Ω'` is EVI on `Ω` with observers restricted to `Ω'`").  Everything here is in an abstract
metric space; nothing is specific to measures.

The results of Muratori–Savaré quoted in Proposition `prelim:EVIprop` (contraction,
monotonicity of the energy, the exponential form, stability and the construction of flows)
are theorems of the Section 2 layer (`EVIPaper/Sec2/MS/`); they are used here, not
re-proved, and no statement of this file has a hypothesis standing for one of them.

* `restrictTo φ A` — the functional `φ` on `A`, `+∞` outside.  An `EVI_λ` solution of
  `restrictTo φ A` is a curve in `A ∩ dom φ` satisfying the integrated EVI of `φ` for the
  observers in `A ∩ dom φ` (`isEVISolutionOn_of_restrictTo`).  This is how "the flow of
  `(𝓜(Ω_R), 𝓔, HK)`" is expressed inside the ambient space `𝓜(Ω)`.  For closed `A` and lower
  semicontinuous `φ` the restriction is lower semicontinuous
  (`lowerSemicontinuous_restrictTo`).
* `restrictedFlow_*` — for a flow of `restrictTo φ A`, `A` closed: membership, monotonicity
  of the energy from `t = 0` on, the exponential EVI `prelim:eq-expEVI` including `s = 0`,
  continuity on `[0,∞)`.
* `isEVIFlow_dist_le` — `λ`-contractivity of an `EVI_λ` flow.
* `exists_lower_on_curve` — a lower semicontinuous `φ > -∞` is bounded below along a curve
  that is continuous on `[s,t]`.
* `intervalIntegrable_energy` — `r ↦ φ(u(r))` is integrable on `[s,t]` when `u` is continuous
  and the energy is bounded there.
* `eviInequality_of_tendsto_curves` — the integrated EVI passes to a uniform limit of curves
  whose energies are bounded below (Fatou, Sec2 `fatou_intervalIntegral`).
* `eviInequality_of_tendsto_observers` — and to a limit of observers converging in distance
  and in energy.
-/

@[expose] public section

namespace EVIPaper.Sec6

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [MetricSpace X]

/-! ### Extended real values -/

omit [MetricSpace X] in
theorem toReal_le_of_le_coe {φ : X → EReal} (hbot : NeverBot φ) {y : X} {B : ℝ}
    (h : φ y ≤ (B : EReal)) : (φ y).toReal ≤ B := by
  have hy : y ∈ dom φ := lt_of_le_of_lt h (EReal.coe_lt_top B)
  rw [← coe_toReal_of_mem_dom hbot hy, EReal.coe_le_coe_iff] at h
  exact h

omit [MetricSpace X] in
theorem coe_le_toReal {φ : X → EReal} {y : X} {c : ℝ} (h : ((c : ℝ) : EReal) ≤ φ y)
    (hy : y ∈ dom φ) : c ≤ (φ y).toReal := by
  have hb : φ y ≠ ⊥ := fun hb => by
    rw [hb] at h
    exact (not_le.2 (EReal.bot_lt_coe c)) h
  rw [← EReal.coe_toReal (ne_of_lt hy) hb, EReal.coe_le_coe_iff] at h
  exact h

omit [MetricSpace X] in
/-- From `φ(y) ≤ φ(x) + c` in `EReal`, `x ∈ dom φ`, to the real inequality. -/
theorem toReal_le_of_le_add_coe {φ : X → EReal} (hbot : NeverBot φ) {x y : X} {c : ℝ}
    (hx : x ∈ dom φ) (h : φ y ≤ φ x + ((c : ℝ) : EReal)) :
    y ∈ dom φ ∧ (φ y).toReal ≤ (φ x).toReal + c := by
  rw [← coe_toReal_of_mem_dom hbot hx, ← EReal.coe_add] at h
  exact ⟨lt_of_le_of_lt h (EReal.coe_lt_top _), toReal_le_of_le_coe hbot h⟩

/-- Lower semicontinuity along a sequence with bounded energies: if `y_k → y`,
`φ(y_k) ≤ B` eventually, then `φ(y) ≤ B`. -/
theorem le_coe_of_tendsto {φ : X → EReal} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {ys : ℕ → X} {y : X} {B : ℝ} (hlim : Tendsto ys atTop (𝓝 y))
    (hev : ∀ᶠ k in atTop, ys k ∈ dom φ ∧ (φ (ys k)).toReal ≤ B) : φ y ≤ (B : EReal) := by
  by_contra h
  have h' : ((B : ℝ) : EReal) < φ y := not_le.1 h
  obtain ⟨k, hk1, hk2, hk3⟩ := ((hlim.eventually (hlsc y (B : EReal) h')).and hev).exists
  have h1 : ((B : ℝ) : EReal) < (((φ (ys k)).toReal : ℝ) : EReal) := by
    rw [coe_toReal_of_mem_dom hbot hk2]
    exact hk1
  have h2 := EReal.coe_lt_coe_iff.1 h1
  linarith

/-! ### The restriction of a functional to a subset -/

open Classical in
/-- **The functional `φ` restricted to `A`**: `φ` on `A` and `+∞` outside.  For
`A = 𝓜(Ω')`, `Ω' ⊂ Ω`, this is the internal energy of `Ω'` seen in `𝓜(Ω)`
(Lemma `prelim:normalise`). -/
noncomputable def restrictTo (φ : X → EReal) (A : Set X) : X → EReal :=
  fun x => if x ∈ A then φ x else ⊤

omit [MetricSpace X] in
theorem restrictTo_of_mem {φ : X → EReal} {A : Set X} {x : X} (hx : x ∈ A) :
    restrictTo φ A x = φ x := by
  simp [restrictTo, hx]

omit [MetricSpace X] in
theorem dom_restrictTo (φ : X → EReal) (A : Set X) : dom (restrictTo φ A) = A ∩ dom φ := by
  ext x
  by_cases hx : x ∈ A <;> simp [dom, restrictTo, hx]

omit [MetricSpace X] in
theorem neverBot_restrictTo {φ : X → EReal} (hbot : NeverBot φ) (A : Set X) :
    NeverBot (restrictTo φ A) := by
  intro x
  by_cases hx : x ∈ A
  · rw [restrictTo_of_mem hx]
    exact hbot x
  · simp [restrictTo, hx]

/-- **Lemma `prelim:normalise`, last assertion, in abstract form**: an `EVI_λ` solution of
the restricted functional is a curve in `A ∩ dom φ` that satisfies the integrated EVI of `φ`
for all observers in `A ∩ dom φ`. -/
theorem isEVISolutionOn_of_restrictTo {φ : X → EReal} {lam : ℝ} {A : Set X} {u : ℝ → X}
    (h : IsEVISolution (restrictTo φ A) lam u) : IsEVISolutionOn φ lam (A ∩ dom φ) u := by
  have hmem : ∀ t : ℝ, 0 < t → u t ∈ A ∩ dom φ := fun t ht => by
    have := h.mem_dom t ht
    rwa [dom_restrictTo] at this
  have heq : ∀ t : ℝ, 0 < t → restrictTo φ A (u t) = φ (u t) := fun t ht =>
    restrictTo_of_mem (hmem t ht).1
  refine ⟨fun t ht => (hmem t ht).2, h.continuousOn, ?_, ?_, fun _ hw => hw.2⟩
  · intro s t hs hst
    have h1 := h.intervalIntegrable s t hs hst
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at h1 ⊢
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioc
    show (restrictTo φ A (u r)).toReal = (φ (u r)).toReal
    rw [heq r (lt_trans hs hr.1)]
  · intro w hw s t hs hst
    have hw' : w ∈ dom (restrictTo φ A) := by
      rw [dom_restrictTo]
      exact hw
    have h1 := h.evi w hw' s t hs hst
    unfold EVIInequality at h1 ⊢
    rw [restrictTo_of_mem hw.1] at h1
    have h2 : ∫ r in s..t, ((restrictTo φ A (u r)).toReal + lam / 2 * dist (u r) w ^ 2)
        = ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) := by
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      rw [uIcc_of_le hst.le] at hr
      show (restrictTo φ A (u r)).toReal + lam / 2 * dist (u r) w ^ 2
        = (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2
      rw [heq r (lt_of_lt_of_le hs hr.1)]
    rw [h2] at h1
    exact h1

/-- The restriction of a lower semicontinuous functional to a closed set is lower
semicontinuous. -/
theorem lowerSemicontinuous_restrictTo {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    {A : Set X} (hA : IsClosed A) : LowerSemicontinuous (restrictTo φ A) := by
  intro x y hy
  by_cases hx : x ∈ A
  · rw [restrictTo_of_mem hx] at hy
    filter_upwards [hlsc x y hy] with z hz
    by_cases hz' : z ∈ A
    · rw [restrictTo_of_mem hz']
      exact hz
    · have e : restrictTo φ A z = ⊤ := by simp [restrictTo, hz']
      rw [e]
      exact lt_of_lt_of_le hy le_top
  · filter_upwards [hA.isOpen_compl.mem_nhds hx] with z hz
    have e : restrictTo φ A z = ⊤ := by
      have hz' : z ∉ A := hz
      simp [restrictTo, hz']
    rw [e]
    exact lt_of_lt_of_le hy le_top

/-! ### Trajectories of a flow of the restricted functional -/

section RestrictedFlow

variable {φ : X → EReal} {lam : ℝ} {A : Set X} {S : ℝ → X → X} {x : X}

/-- The trajectories of a flow of `restrictTo φ A` satisfy the integrated EVI of `φ` with
observers in `A ∩ dom φ`. -/
theorem restrictedFlow_sol (hS : IsEVIFlow (restrictTo φ A) lam A S) (hx : x ∈ A) :
    IsEVISolutionOn φ lam (A ∩ dom φ) (fun r : ℝ => S r x) :=
  isEVISolutionOn_of_restrictTo (hS.solution x hx)

theorem restrictedFlow_startsAt (hS : IsEVIFlow (restrictTo φ A) lam A S) (hx : x ∈ A) :
    StartsAt (fun r : ℝ => S r x) ((fun r : ℝ => S r x) 0) := by
  show StartsAt (fun r : ℝ => S r x) (S 0 x)
  rw [hS.map_zero x hx]
  exact hS.startsAt x hx

theorem restrictedFlow_mem (hS : IsEVIFlow (restrictTo φ A) lam A S) (hx : x ∈ A)
    (hxd : x ∈ dom φ) {t : ℝ} (ht : 0 ≤ t) : S t x ∈ A ∩ dom φ := by
  rcases eq_or_lt_of_le ht with h0 | hpos
  · rw [← h0, hS.map_zero x hx]
    exact ⟨hx, hxd⟩
  · have := (hS.solution x hx).mem_dom t hpos
    rwa [dom_restrictTo] at this

/-- Monotonicity of the energy at positive times, in terms of `φ`. -/
theorem restrictedFlow_mono_pos (hS : IsEVIFlow (restrictTo φ A) lam A S) (hA : IsClosed A)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hx : x ∈ A) :
    ∀ a b : ℝ, 0 < a → a ≤ b → (φ (S b x)).toReal ≤ (φ (S a x)).toReal := by
  intro a b ha hab
  have hsol := hS.solution x hx
  have hma : S a x ∈ A ∩ dom φ := by
    have := hsol.mem_dom a ha
    rwa [dom_restrictTo] at this
  have hmb : S b x ∈ A ∩ dom φ := by
    have := hsol.mem_dom b (lt_of_lt_of_le ha hab)
    rwa [dom_restrictTo] at this
  have h1 : restrictTo φ A (S b x) ≤ restrictTo φ A (S a x) :=
    hsol.energy_antitone' (neverBot_restrictTo hbot A) (lowerSemicontinuous_restrictTo hlsc hA)
      ha hab
  rw [restrictTo_of_mem hma.1, restrictTo_of_mem hmb.1] at h1
  exact EReal.toReal_le_toReal h1 (hbot _) (ne_of_lt hma.2)

/-- **The exponential EVI `prelim:eq-expEVI` for the trajectories of the flow**, for all
`0 ≤ s < t` and observers in `A ∩ dom φ`. -/
theorem restrictedFlow_expEVI (hS : IsEVIFlow (restrictTo φ A) lam A S) (hA : IsClosed A)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hx : x ∈ A) {w : X}
    (hw : w ∈ A ∩ dom φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ExpEVIInequality φ lam (fun r : ℝ => S r x) w s t := by
  have hpos := restrictedFlow_mono_pos hS hA hbot hlsc hx
  have hsol := restrictedFlow_sol hS hx
  rcases eq_or_lt_of_le hs with h0 | hspos
  · subst h0
    exact hsol.expEVI_zero hpos hw (restrictedFlow_startsAt hS hx) hst
  · exact hsol.expEVI hpos hw hspos hst.le

/-- **Monotonicity of the energy from `t = 0` on** (`φ(S_t x) ≤ φ(x)` included). -/
theorem restrictedFlow_energy_mono (hS : IsEVIFlow (restrictTo φ A) lam A S) (hA : IsClosed A)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hx : x ∈ A)
    (hxd : x ∈ dom φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (φ (S t x)).toReal ≤ (φ (S s x)).toReal := by
  have hpos := restrictedFlow_mono_pos hS hA hbot hlsc hx
  rcases eq_or_lt_of_le hs with h0 | hspos
  · subst h0
    rcases eq_or_lt_of_le hst with h1 | htpos
    · rw [← h1]
    · have hw : (fun r : ℝ => S r x) 0 ∈ A ∩ dom φ := by
        show S 0 x ∈ A ∩ dom φ
        rw [hS.map_zero x hx]
        exact ⟨hx, hxd⟩
      exact (restrictedFlow_sol hS hx).energy_le_start hpos hw (restrictedFlow_startsAt hS hx)
        htpos
  · exact hpos s t hspos hst

end RestrictedFlow

/-! ### Continuity and integrability -/

/-- A curve that is continuous on `(0,∞)` and starts at `u 0` is continuous on `[0,∞)`. -/
theorem continuousOn_Ici_of_startsAt {u : ℝ → X} (hc : ContinuousOn u (Ioi 0))
    (h0 : StartsAt u (u 0)) : ContinuousOn u (Ici 0) := by
  intro r hr
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ r from hr) with h | h
  · subst h
    exact continuousWithinAt_Ioi_iff_Ici.1 h0
  · exact (hc.continuousAt (Ioi_mem_nhds h)).continuousWithinAt

/-- The trajectory of a flow of the restricted functional is continuous on `[0,∞)`. -/
theorem restrictedFlow_continuousOn {φ : X → EReal} {lam : ℝ} {A : Set X} {S : ℝ → X → X}
    {x : X} (hS : IsEVIFlow (restrictTo φ A) lam A S) (hx : x ∈ A) :
    ContinuousOn (fun r : ℝ => S r x) (Ici 0) :=
  continuousOn_Ici_of_startsAt (hS.solution x hx).continuousOn (restrictedFlow_startsAt hS hx)

/-- A uniform limit of curves continuous on `I` is continuous on `I`. -/
theorem continuousOn_of_uniform_limit {uk : ℕ → ℝ → X} {u : ℝ → X} {I : Set ℝ}
    (hck : ∀ k : ℕ, ContinuousOn (uk k) I) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hdist : ∀ k : ℕ, ∀ r ∈ I, dist (uk k r) (u r) ≤ δ k) : ContinuousOn u I := by
  have hunif : TendstoUniformlyOn uk u atTop I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hδ.eventually (gt_mem_nhds hε)] with k hk r hr
    rw [dist_comm]
    exact lt_of_le_of_lt (hdist k r hr) hk
  exact hunif.continuousOn (Filter.Eventually.of_forall hck).frequently

/-- A curve continuous on every `[0,T]` is continuous on `[0,∞)`. -/
theorem continuousOn_Ici_of_forall_Icc {u : ℝ → X}
    (h : ∀ T : ℝ, 0 < T → ContinuousOn u (Icc 0 T)) : ContinuousOn u (Ici 0) := by
  intro r hr
  have hr0 : (0 : ℝ) ≤ r := hr
  have h1 := h (r + 1) (by linarith) r ⟨hr0, by linarith⟩
  refine h1.mono_of_mem_nhdsWithin ?_
  have h2 : Iic (r + 1) ∈ 𝓝 r := Iic_mem_nhds (by linarith)
  have h3 : Ici (0 : ℝ) ∩ Iic (r + 1) ∈ 𝓝[Ici 0] r := inter_mem_nhdsWithin _ h2
  exact h3

/-- A lower semicontinuous functional `φ > -∞` is bounded below along a curve that is
continuous on `[s,t]` (a lower semicontinuous function attains its minimum on a compact
set). -/
theorem exists_lower_on_curve {φ : X → EReal} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {u : ℝ → X} {s t : ℝ} (hcont : ContinuousOn u (Icc s t)) :
    ∃ c : ℝ, ∀ r ∈ Icc s t, ((-c : ℝ) : EReal) ≤ φ (u r) := by
  rcases (Icc s t).eq_empty_or_nonempty with he | hne
  · exact ⟨0, fun r hr => by rw [he] at hr; exact absurd hr (Set.notMem_empty r)⟩
  have hl : LowerSemicontinuousOn (φ ∘ u) (Icc s t) :=
    (hlsc.lowerSemicontinuousOn univ).comp hcont (fun _ _ => mem_univ _)
  obtain ⟨r₀, _, hmin⟩ := hl.exists_isMinOn hne isCompact_Icc
  have hmin' : ∀ r ∈ Icc s t, φ (u r₀) ≤ φ (u r) := fun r hr => isMinOn_iff.1 hmin r hr
  rcases eq_top_or_lt_top (φ (u r₀)) with htop | hlt
  · refine ⟨0, fun r hr => ?_⟩
    have h1 := hmin' r hr
    rw [htop] at h1
    exact le_trans le_top h1
  · refine ⟨-(φ (u r₀)).toReal, fun r hr => ?_⟩
    rw [neg_neg, EReal.coe_toReal hlt.ne (hbot _)]
    exact hmin' r hr

/-- **Integrability of the energy along a curve**: if `u` is continuous on `[s,t]`, `φ` is
lower semicontinuous and `a ≤ φ(u(r)) ≤ b` on `[s,t]`, then `r ↦ φ(u(r))` is integrable. -/
theorem intervalIntegrable_energy {φ : X → EReal} (hlsc : LowerSemicontinuous φ) {u : ℝ → X}
    {s t a b : ℝ} (hst : s ≤ t) (hcont : ContinuousOn u (Icc s t))
    (hbd : ∀ r ∈ Icc s t, a ≤ (φ (u r)).toReal ∧ (φ (u r)).toReal ≤ b) :
    IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal) volume s t := by
  have hproj : Continuous (fun r : ℝ => max s (min r t)) := by fun_prop
  have hmem : ∀ r : ℝ, max s (min r t) ∈ Icc s t := fun r =>
    ⟨le_max_left _ _, max_le hst (min_le_right _ _)⟩
  have hu' : Continuous (fun r : ℝ => u (max s (min r t))) :=
    hcont.comp_continuous hproj hmem
  have hmeas : Measurable (fun r : ℝ => (φ (u (max s (min r t)))).toReal) :=
    measurable_ereal_toReal.comp (hlsc.comp hu').measurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have h1 : IntegrableOn (fun r : ℝ => (φ (u (max s (min r t)))).toReal) (Ioc s t) volume := by
    refine Measure.integrableOn_of_bounded (M := |a| + |b|) measure_Ioc_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have e : max s (min r t) = r := by rw [min_eq_left hr.2, max_eq_right hr.1.le]
    rw [e, Real.norm_eq_abs, abs_le]
    have h2 := hbd r ⟨hr.1.le, hr.2⟩
    constructor
    · linarith [neg_abs_le a, abs_nonneg b, h2.1]
    · linarith [le_abs_self b, abs_nonneg a, h2.2]
  refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioc
  show (φ (u (max s (min r t)))).toReal = (φ (u r)).toReal
  rw [min_eq_left hr.2, max_eq_right hr.1.le]

/-! ### Passing the integrated EVI to limits -/

/-- An elementary bound: `|a² - b²| ≤ δ (2B + δ)` if `|a - b| ≤ d ≤ δ` and `b ≤ B`. -/
theorem abs_sq_sub_sq_le {a b d δ B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ d + b)
    (hba : b ≤ d + a) (hd : d ≤ δ) (hδ : 0 ≤ δ) (hB : b ≤ B) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * B + δ) := by
  have k1 : (a - b) * (a + b) ≤ d * (a + b) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have k2 : (b - a) * (a + b) ≤ d * (a + b) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hd0 : 0 ≤ d := by linarith
  have k3 : d * (a + b) ≤ δ * (2 * B + δ) :=
    mul_le_mul hd (by linarith) (by linarith) hδ
  rw [abs_le]
  constructor <;> nlinarith

/-- **The integrated EVI passes to a uniform limit of curves** (Fatou's lemma for the energy
term; this is the argument "distances converge and the energy term satisfies Fatou's lemma
with that common lower bound" in the proof of Theorem `hk:main`). -/
theorem eviInequality_of_tendsto_curves {φ : X → EReal} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {lam : ℝ} {uk : ℕ → ℝ → X} {u : ℝ → X} {w : X}
    {s t c₀ : ℝ} (hst : s ≤ t)
    (hk : ∀ k : ℕ, EVIInequality φ lam (uk k) w s t)
    (hck : ∀ k : ℕ, ContinuousOn (uk k) (Icc s t)) (hc : ContinuousOn u (Icc s t))
    (hfk : ∀ k : ℕ, IntervalIntegrable (fun r : ℝ => (φ (uk k r)).toReal) volume s t)
    (hf : IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal) volume s t)
    (hdomk : ∀ k : ℕ, ∀ r ∈ Icc s t, uk k r ∈ dom φ) (hdom : ∀ r ∈ Icc s t, u r ∈ dom φ)
    (hlowk : ∀ k : ℕ, ∀ r ∈ Icc s t, -c₀ ≤ (φ (uk k r)).toReal)
    (hlow : ∀ r ∈ Icc s t, -c₀ ≤ (φ (u r)).toReal)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hdist : ∀ k : ℕ, ∀ r ∈ Icc s t, dist (uk k r) (u r) ≤ δ k) :
    EVIInequality φ lam u w s t := by
  have hsmem : s ∈ Icc s t := left_mem_Icc.2 hst
  have htmem : t ∈ Icc s t := right_mem_Icc.2 hst
  have hδ0 : ∀ k : ℕ, 0 ≤ δ k := fun k => dist_nonneg.trans (hdist k s hsmem)
  have hpt : ∀ r ∈ Icc s t, Tendsto (fun k : ℕ => uk k r) atTop (𝓝 (u r)) := fun r hr =>
    tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun k => hdist k r hr) hδ)
  have hdc : ∀ v : ℝ → X, ContinuousOn v (Icc s t) →
      ContinuousOn (fun r : ℝ => dist (v r) w) (Icc s t) := fun v hv r hr =>
    Filter.Tendsto.dist (hv r hr) tendsto_const_nhds
  have hdw : ∀ v : ℝ → X, ContinuousOn v (Icc s t) →
      IntervalIntegrable (fun r : ℝ => lam / 2 * dist (v r) w ^ 2) volume s t := by
    intro v hv
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hst]
    exact continuousOn_const.mul ((hdc v hv).pow 2)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hdc u hc)
  have hB' : ∀ r ∈ Icc s t, dist (u r) w ≤ B := fun r hr => hB (mem_image_of_mem _ hr)
  have hI : Tendsto (fun k : ℕ => ∫ r in s..t, lam / 2 * dist (uk k r) w ^ 2) atTop
      (𝓝 (∫ r in s..t, lam / 2 * dist (u r) w ^ 2)) := by
    refine tendsto_intervalIntegral_of_dist_le hst
      (δ := fun k => |lam / 2| * (δ k * (2 * B + δ k)))
      (fun k => hdw _ (hck k)) (hdw _ hc) ?_ ?_
    · have h1 := (hδ.mul (hδ.const_add (2 * B))).const_mul |lam / 2|
      simpa using h1
    · intro k r hr
      have h3 := dist_triangle (uk k r) (u r) w
      have h4 := dist_triangle (u r) (uk k r) w
      rw [dist_comm (u r) (uk k r)] at h4
      have e : lam / 2 * dist (uk k r) w ^ 2 - lam / 2 * dist (u r) w ^ 2
          = lam / 2 * (dist (uk k r) w ^ 2 - dist (u r) w ^ 2) := by ring
      rw [e, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_sq_sub_sq_le dist_nonneg dist_nonneg h3 h4 (hdist k r hr) (hδ0 k) (hB' r hr))
        (abs_nonneg _)
  have hfat : ∫ r in s..t, (φ (u r)).toReal
      ≤ (t - s) * (φ w).toReal - 1 / 2 * dist (u t) w ^ 2 + 1 / 2 * dist (u s) w ^ 2
        - ∫ r in s..t, lam / 2 * dist (u r) w ^ 2 := by
    refine fatou_intervalIntegral (f := fun k r => (φ (uk k r)).toReal)
      (g := fun r => (φ (u r)).toReal) (c₀ := c₀) hst hfk hf
      (fun k r hr => hlowk k r ⟨hr.1.le, hr.2⟩) (fun r hr => hlow r ⟨hr.1.le, hr.2⟩) ?_
      (R := fun k => (t - s) * (φ w).toReal - 1 / 2 * dist (uk k t) w ^ 2
        + 1 / 2 * dist (uk k s) w ^ 2 - ∫ r in s..t, lam / 2 * dist (uk k r) w ^ 2) ?_ ?_
    · intro r hr y hy
      have hr' : r ∈ Icc s t := ⟨hr.1.le, hr.2⟩
      have hy' : ((y : ℝ) : EReal) < φ (u r) := by
        rw [← coe_toReal_of_mem_dom hbot (hdom r hr')]
        exact EReal.coe_lt_coe_iff.2 hy
      filter_upwards [(hpt r hr').eventually (hlsc (u r) y hy')] with k hk
      rw [← coe_toReal_of_mem_dom hbot (hdomk k r hr')] at hk
      exact EReal.coe_lt_coe_iff.1 hk
    · exact ((tendsto_const_nhds.sub
        ((((hpt t htmem).dist tendsto_const_nhds).pow 2).const_mul (1 / 2))).add
        ((((hpt s hsmem).dist tendsto_const_nhds).pow 2).const_mul (1 / 2))).sub hI
    · refine Filter.Eventually.of_forall fun k => ?_
      have h1 := hk k
      unfold EVIInequality at h1
      rw [intervalIntegral.integral_add (hfk k) (hdw _ (hck k))] at h1
      linarith
  unfold EVIInequality
  rw [intervalIntegral.integral_add hf (hdw _ hc)]
  linarith

/-- **The integrated EVI passes to a limit of observers** that converge in distance and in
energy ("truncating any `w ∈ dom 𝓔` gives `P_R w → w`, `𝓔(P_R w) → 𝓔(w)`, so the inequality
holds for all observers", proof of Theorem `hk:main`). -/
theorem eviInequality_of_tendsto_observers {φ : X → EReal} {lam : ℝ} {u : ℝ → X}
    {wk : ℕ → X} {w : X} {s t : ℝ} (hst : s ≤ t)
    (hk : ∀ k : ℕ, EVIInequality φ lam u (wk k) s t) (hc : ContinuousOn u (Icc s t))
    (hf : IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal) volume s t)
    (hlim : Tendsto wk atTop (𝓝 w))
    (hφ : Tendsto (fun k : ℕ => (φ (wk k)).toReal) atTop (𝓝 (φ w).toReal)) :
    EVIInequality φ lam u w s t := by
  unfold EVIInequality at hk ⊢
  have hsmem : s ∈ Icc s t := left_mem_Icc.2 hst
  have htmem : t ∈ Icc s t := right_mem_Icc.2 hst
  have hdc : ∀ z : X, ContinuousOn (fun r : ℝ => dist (u r) z) (Icc s t) := fun z r hr =>
    Filter.Tendsto.dist (hc r hr) tendsto_const_nhds
  have hdw : ∀ z : X, IntervalIntegrable
      (fun r : ℝ => (φ (u r)).toReal + lam / 2 * dist (u r) z ^ 2) volume s t := by
    intro z
    refine hf.add (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le hst]
    exact continuousOn_const.mul ((hdc z).pow 2)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hdc w)
  have h0 : Tendsto (fun k : ℕ => dist (wk k) w) atTop (𝓝 0) := by
    have h1 := hlim.dist (tendsto_const_nhds (x := w))
    rwa [dist_self] at h1
  have hI : Tendsto (fun k : ℕ => ∫ r in s..t,
      ((φ (u r)).toReal + lam / 2 * dist (u r) (wk k) ^ 2)) atTop
      (𝓝 (∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2))) := by
    refine tendsto_intervalIntegral_of_dist_le hst
      (δ := fun k => |lam / 2| * (dist (wk k) w * (2 * B + dist (wk k) w)))
      (fun k => hdw (wk k)) (hdw w) ?_ ?_
    · have h1 := (h0.mul (h0.const_add (2 * B))).const_mul |lam / 2|
      simpa using h1
    · intro k r hr
      have hb : dist (u r) w ≤ B := hB (mem_image_of_mem _ hr)
      have h3 := dist_triangle (u r) (wk k) w
      have h4 := dist_triangle (u r) w (wk k)
      rw [dist_comm w (wk k)] at h4
      have e : (φ (u r)).toReal + lam / 2 * dist (u r) (wk k) ^ 2
          - ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2)
          = lam / 2 * (dist (u r) (wk k) ^ 2 - dist (u r) w ^ 2) := by ring
      rw [e, abs_mul]
      refine mul_le_mul_of_nonneg_left
        (abs_sq_sub_sq_le dist_nonneg dist_nonneg ?_ ?_ le_rfl dist_nonneg hb) (abs_nonneg _)
      · linarith
      · linarith
  have hLHS : Tendsto (fun k : ℕ => 1 / 2 * dist (u t) (wk k) ^ 2
      - 1 / 2 * dist (u s) (wk k) ^ 2
      + ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) (wk k) ^ 2)) atTop
      (𝓝 (1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u s) w ^ 2
      + ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2))) :=
    (((((tendsto_const_nhds (x := u t)).dist hlim).pow 2).const_mul (1 / 2)).sub
      ((((tendsto_const_nhds (x := u s)).dist hlim).pow 2).const_mul (1 / 2))).add hI
  have hRHS : Tendsto (fun k : ℕ => (t - s) * (φ (wk k)).toReal) atTop
      (𝓝 ((t - s) * (φ w).toReal)) := hφ.const_mul _
  exact le_of_tendsto_of_tendsto' hLHS hRHS hk

/-! ### Contractivity of flows -/

/-- **An `EVI_λ` flow is `λ`-contractive** (the sentence after Proposition
`prelim:EVIprop`): the Sec2 theorem `evi_flow_contraction`, under the name used in
Sections 6–8. -/
theorem isEVIFlow_dist_le {φ : X → EReal} {lam : ℝ} {D : Set X} {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam D S) {x y : X} (hx : x ∈ D) (hy : y ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    dist (S t x) (S t y) ≤ Real.exp (-lam * t) * dist x y :=
  evi_flow_contraction hS hx hy ht

/-! ### Truncations, and limits of families of curves with a Cauchy rate

Used by the exhaustion skeletons of Section 6 (`Exhaustion`) and Section 8
(`SubExhaustion`). -/

/-- From `d²(x,y) ≤ δ² a` to `d(x,y) ≤ |δ| √a`. -/
theorem dist_le_abs_mul_sqrt {x y : X} {δ a : ℝ} (ha : 0 ≤ a)
    (h : dist x y ^ 2 ≤ δ ^ 2 * a) : dist x y ≤ |δ| * √a := by
  have h2 : dist x y ^ 2 ≤ (|δ| * √a) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt ha]
    exact h
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-- If `d(P R, x) ≤ |δ| √(a R)` for large `R` and `a R → 0`, then `P R → x`. -/
theorem tendsto_of_dist_le_abs_mul_sqrt {P : ℝ → X} {x : X} {δ Rmin : ℝ} {a : ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (h : ∀ R : ℝ, Rmin ≤ R → dist (P R) x ≤ |δ| * √(a R)) :
    Tendsto P atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun R : ℝ => |δ| * √(a R)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun R : ℝ => √(a R)) atTop (𝓝 (√0)) :=
      (Real.continuous_sqrt.tendsto 0).comp ha
    have h3 := h2.const_mul |δ|
    rwa [Real.sqrt_zero, mul_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [eventually_ge_atTop Rmin] with R hR
  exact h R hR

section CauchyRate

variable {F : ℝ → ℝ → X} {C₂ R₁ T : ℝ}

/-- A family `F R` of curves with `d(F R t, F R' t) ≤ C₂ R^{-1/6}` on `[0,T]` for
`R' ≥ R ≥ R₁` converges, along the integers, to its `limUnder`, at every `t ∈ [0,T]`. -/
theorem tendsto_limUnder_of_cauchy_rate [CompleteSpace X] [Nonempty X]
    (hc : ∀ R R' : ℝ, R₁ ≤ R → R ≤ R' → ∀ t ∈ Icc (0 : ℝ) T,
      dist (F R t) (F R' t) ≤ C₂ * R ^ (-(1 / 6) : ℝ)) {t : ℝ} (htm : t ∈ Icc (0 : ℝ) T) :
    Tendsto (fun k : ℕ => F (k : ℝ) t) atTop (𝓝 (limUnder atTop fun k : ℕ => F (k : ℝ) t)) := by
  have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrate : Tendsto (fun k : ℕ => C₂ * (k : ℝ) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hnat
    have h2 := h1.const_mul C₂
    rwa [mul_zero] at h2
  have hcs : CauchySeq (fun k : ℕ => F (k : ℝ) t) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN1, hN2⟩ := ((hrate.eventually (gt_mem_nhds hε)).and
      (hnat.eventually (eventually_ge_atTop R₁))).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm]
    exact lt_of_le_of_lt (hc N n hN2 (by exact_mod_cast hn) t htm) hN1
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcs)

/-- The rate passes to the limit: `d(F R t, lim_k F k t) ≤ C₂ R^{-1/6}` for `R ≥ R₁`. -/
theorem dist_limUnder_le_of_cauchy_rate [CompleteSpace X] [Nonempty X]
    (hc : ∀ R R' : ℝ, R₁ ≤ R → R ≤ R' → ∀ t ∈ Icc (0 : ℝ) T,
      dist (F R t) (F R' t) ≤ C₂ * R ^ (-(1 / 6) : ℝ)) {R : ℝ} (hR : R₁ ≤ R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    dist (F R t) (limUnder atTop fun k : ℕ => F (k : ℝ) t) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
  have hlim := tendsto_limUnder_of_cauchy_rate hc ht
  have h1 : Tendsto (fun k : ℕ => dist (F R t) (F (k : ℝ) t)) atTop
      (𝓝 (dist (F R t) (limUnder atTop fun k : ℕ => F (k : ℝ) t))) :=
    tendsto_const_nhds.dist hlim
  refine le_of_tendsto h1 ?_
  have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop R)] with k hk
  exact hc R k hR hk t ht

/-- From a rate `d(F R t, u t) ≤ C₂ R^{-1/6}` for `R ≥ R₁ ≥ R₀`: a sequence of radii
`ρ k → ∞`, above `R₀` and a prescribed `Rw`, along which `F (ρ k)` converges to `u` uniformly
on `[0,T]`. -/
theorem exists_approx_of_rate {u : ℝ → X}
    (hc : ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T, dist (F R t) (u t) ≤ C₂ * R ^ (-(1 / 6) : ℝ))
    {R₀ : ℝ} (hR₁ : R₀ ≤ R₁) (Rw : ℝ) :
    ∃ ρ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ k : ℕ, R₀ ≤ ρ k ∧ Rw ≤ ρ k) ∧
      ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T, dist (F (ρ k) t) (u t) ≤ δ k := by
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) := fun k => Nat.cast_nonneg k
  refine ⟨fun k => (k : ℝ) + max R₁ Rw, fun k => C₂ * ((k : ℝ) + max R₁ Rw) ^ (-(1 / 6) : ℝ),
    ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun k : ℕ => (k : ℝ) + max R₁ Rw) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + max R₁ Rw) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp h1
    have h3 := h2.const_mul C₂
    rwa [mul_zero] at h3
  · intro k
    exact ⟨by linarith [le_max_left R₁ Rw, hk0 k], by linarith [le_max_right R₁ Rw, hk0 k]⟩
  · intro k t ht
    exact hc _ (by linarith [le_max_left R₁ Rw, hk0 k]) t ht

end CauchyRate

end EVIPaper.Sec6
