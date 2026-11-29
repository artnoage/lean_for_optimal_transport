module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec3.ReactionObstruction
public import EVIPaper.Sec4.NegativePowers
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.Energy
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Found.R.EnergyLowerSemicontinuity
public import EVIPaper.Found.R.SubdomainEnergy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! Obstructions on infinite-volume Borel domains and escape for negative-power flows with finite reference measures.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

noncomputable section

namespace EVIPaper.Sec6.InfiniteVolume

open MeasureTheory Set Filter Topology Real EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal

/-! ## Part 0: Abstract Metric-Space EVI No-Go (Theorem 1.1(1)) -/

/-- **Theorem 1.1(1) (Abstract metric-space EVI no-go).** -/
theorem no_evi_of_unbounded_below_on_balls {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {lam : ℝ} {W : Set X} {u : ℝ → X}
    (hunb : ∀ x : X, ∃ R : ℝ, 0 ≤ R ∧ ∀ B : ℝ, ∃ w ∈ W, dist x w ≤ R ∧ (φ w).toReal < B) :
    ¬ IsEVISolutionOn φ lam W u := by
  intro hu
  obtain ⟨R, hR, hB⟩ := hunb (u 1)
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le zero_lt_one hr.1
  have hcont : ContinuousOn (fun r : ℝ => dist (u r) (u 1)) (Icc (1 : ℝ) 2) :=
    continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.exists_norm_le
  let I0 : ℝ := ∫ r in (1 : ℝ)..2, (φ (u r)).toReal
  let C0 : ℝ := I0 - 1 / 2 * R ^ 2 - |lam| / 2 * (M + R) ^ 2
  obtain ⟨w, hwW, hwR, hwlt⟩ := hB C0
  have hevi := hu.evi w hwW 1 2 zero_lt_one (by norm_num)
  unfold EVIInequality at hevi
  have hphi_int : IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal) volume 1 2 :=
    hu.intervalIntegrable 1 2 zero_lt_one (by norm_num)
  have hdist_cont : ContinuousOn (fun r : ℝ => lam / 2 * dist (u r) w ^ 2) (Icc (1 : ℝ) 2) :=
    continuousOn_const.mul ((continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2)
  have hdist_int : IntervalIntegrable (fun r : ℝ => lam / 2 * dist (u r) w ^ 2) volume 1 2 :=
    hdist_cont.intervalIntegrable_of_Icc (by norm_num)
  have hsplit :
      (∫ r in (1 : ℝ)..2, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2))
        = I0 + ∫ r in (1 : ℝ)..2, (lam / 2 * dist (u r) w ^ 2) :=
    intervalIntegral.integral_add hphi_int hdist_int
  have hlower :
      -(|lam| / 2 * (M + R) ^ 2) ≤ ∫ r in (1 : ℝ)..2, (lam / 2 * dist (u r) w ^ 2) := by
    have hconst :
        ∫ r in (1 : ℝ)..2, (-(|lam| / 2 * (M + R) ^ 2) : ℝ) = -(|lam| / 2 * (M + R) ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hdist_int
    intro r hr
    have hdist_u : dist (u r) (u 1) ≤ M := by
      have := hM (dist (u r) (u 1)) ⟨r, hr, rfl⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at this
    have htri : dist (u r) w ≤ M + R := (dist_triangle (u r) (u 1) w).trans (add_le_add hdist_u hwR)
    have hsq : dist (u r) w ^ 2 ≤ (M + R) ^ 2 := pow_le_pow_left₀ dist_nonneg htri 2
    have hlam_le : -|lam| ≤ lam := neg_abs_le lam
    have h1 : -(|lam| / 2) * (M + R) ^ 2 ≤ -(|lam| / 2) * dist (u r) w ^ 2 := by
      nlinarith [abs_nonneg lam]
    have h2 : -(|lam| / 2) * dist (u r) w ^ 2 ≤ lam / 2 * dist (u r) w ^ 2 := by
      nlinarith [sq_nonneg (dist (u r) w)]
    linarith
  have h12 : 0 ≤ 1 / 2 * dist (u 2) w ^ 2 := by positivity
  have h11 : -(1 / 2 * R ^ 2) ≤ -(1 / 2 * dist (u 1) w ^ 2) := by
    have := pow_le_pow_left₀ dist_nonneg hwR 2
    linarith
  rw [hsplit] at hevi
  have hC0_le : C0 ≤ (2 - 1 : ℝ) * (φ w).toReal := by dsimp only [C0]; linarith
  linarith

/-- Every finite-radius ball has a real lower bound for the observer energies of an
existing EVI solution when its observers exclude minus infinity (E6 Theorem 1.1(1),
codex). The triangle inequality allows any center. -/
theorem observer_energy_bounded_below_on_closedBall {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {lam : ℝ} {W : Set X} {u : ℝ → X}
    (hu : IsEVISolutionOn φ lam W u) (hbot : ∀ w ∈ W, φ w ≠ ⊥)
    (x : X) {R : ℝ} (hR : 0 ≤ R) :
    ∃ m : ℝ, ∀ w ∈ W, dist x w ≤ R → (m : EReal) ≤ φ w := by
  by_contra! h
  apply no_evi_of_unbounded_below_on_balls (φ := φ) (lam := lam) (W := W) (u := u) ?_ hu
  intro y
  refine ⟨dist y x + R, add_nonneg dist_nonneg hR, fun B ↦ ?_⟩
  obtain ⟨w, hw, hr, hval⟩ := h B
  have hreal : (φ w).toReal < B := by
    apply EReal.coe_lt_coe_iff.mp
    exact (EReal.coe_toReal_le (hbot w hw)).trans_lt hval
  exact ⟨w, hw, (dist_triangle y x w).trans (add_le_add le_rfl hr), hreal⟩

/-! ## Part 1: Sharp Canonical Theorem 1.1(2) on Arbitrary Infinite-Volume Borel `Ω ⊆ ℝ^d` (`d ≥ 1`) -/

/-- Closed `L^∞`-cube of half-side `r` in `EuclideanSpace ℝ (Fin d)`. -/
def closedCube (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i| ≤ r}

/-- Open `L^∞`-cube of half-side `r` in `EuclideanSpace ℝ (Fin d)`. -/
def openCube (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i| < r}

private lemma closedCube_eq_pi (d : ℕ) (r : ℝ) :
    closedCube d r =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d => Icc (-r) r) := by
  ext x
  simp only [closedCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
  rfl

private lemma openCube_eq_pi (d : ℕ) (r : ℝ) :
    openCube d r =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d => Ioo (-r) r) := by
  ext x
  simp only [openCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ioo, abs_lt]
  rfl

private lemma isClosed_closedCube (d : ℕ) (r : ℝ) : IsClosed (closedCube d r) := by
  have heq : closedCube d r = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| ≤ r} := by
    ext x; simp [closedCube]
  rw [heq]
  exact isClosed_iInter fun i =>
    isClosed_le (((continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous).abs) continuous_const

lemma measurableSet_closedCube (d : ℕ) (r : ℝ) : MeasurableSet (closedCube d r) :=
  (isClosed_closedCube d r).measurableSet

/-- The closed coordinate cube of radius `r` lies in the Euclidean ball of radius `√d r`. -/
lemma closedCube_subset_closedBall (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    closedCube d r ⊆ Metric.closedBall 0 (Real.sqrt d * r) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt d * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = (d : ℝ) * r ^ 2 := by simp
  have h1 : ‖x‖ ≤ |Real.sqrt d * r| := by
    nlinarith [norm_nonneg x, abs_nonneg (Real.sqrt d * r), sq_abs (Real.sqrt d * r)]
  rwa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr)] at h1

private lemma isBounded_closedCube {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    Bornology.IsBounded (closedCube d r) := by
  rcases le_or_gt 0 r with hr | hr
  · exact Metric.isBounded_closedBall.subset (closedCube_subset_closedBall d hr)
  · have hemp : closedCube d r = ∅ := by
      ext x; simp only [closedCube, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨⟨0, by omega⟩, by linarith [abs_nonneg (x ⟨0, by omega⟩)]⟩
    rw [hemp]; exact Bornology.isBounded_empty

private lemma volume_closedCube_eq (d : ℕ) {r : ℝ} (_hr : 0 ≤ r) :
    volume (closedCube d r) = ENNReal.ofReal (2 * r) ^ d := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [closedCube_eq_pi]
  have hpre : (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d => Icc (-r) r) =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi fun _ : Fin d => Icc (-r) r) := rfl
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (Set.univ.pi fun _ : Fin d => Icc (-r) r) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **Prescribed-volume bounded Borel subset theorem (Theorem 1.1(2) geometric core):**
For every `d ≥ 1`, every measurable set `Ω ⊆ EuclideanSpace ℝ (Fin d)` of infinite Lebesgue
measure `volume Ω = ⊤`, and every `V > 0`, there exists `r > 0` such that `A = Ω ∩ closedCube d r`
is a bounded measurable subset of `Ω` with exact volume `volume A = ENNReal.ofReal V`. -/
theorem exists_bounded_borel_subset_of_volume {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω = ⊤)
    {V : ℝ} (hV : 0 < V) :
    ∃ r : ℝ, 0 < r ∧
      volume (Ω ∩ closedCube d r) = ENNReal.ofReal V := by
  let f : ℝ → ℝ := fun r => (volume (Ω ∩ closedCube d r)).toReal
  have hfin : ∀ r ≥ 0, volume (Ω ∩ closedCube d r) ≠ ⊤ := fun r hr => by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    rw [volume_closedCube_eq d hr]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hf_zero : f 0 = 0 := by
    dsimp only [f]
    have h0 : volume (Ω ∩ closedCube d 0) = 0 := by
      refine measure_mono_null inter_subset_right ?_
      rw [volume_closedCube_eq d le_rfl, mul_zero, ENNReal.ofReal_zero, zero_pow (by omega)]
    rw [h0, ENNReal.toReal_zero]
  have hf_mono : MonotoneOn f (Ici 0) := by
    intro r₁ hr₁ r₂ hr₂ hle
    refine ENNReal.toReal_mono (hfin r₂ hr₂) (measure_mono fun x hx => ⟨hx.1, fun i => (hx.2 i).trans hle⟩)
  -- Continuity of f on [0, ∞): |f r₂ - f r₁| ≤ volume (closedCube r₂) - volume (closedCube r₁)
  have hf_diff : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ →
      f r₂ - f r₁ ≤ (2 * r₂) ^ d - (2 * r₁) ^ d := by
    intro r₁ r₂ hr₁ hle
    have hr₂ : 0 ≤ r₂ := hr₁.trans hle
    have hsub : Ω ∩ closedCube d r₁ ⊆ Ω ∩ closedCube d r₂ :=
      fun x hx => ⟨hx.1, fun i => (hx.2 i).trans hle⟩
    have hmeas1 : MeasurableSet (Ω ∩ closedCube d r₁) := hΩ.inter (measurableSet_closedCube d r₁)
    have hsub_diff : (Ω ∩ closedCube d r₂) \ (Ω ∩ closedCube d r₁) ⊆ closedCube d r₂ \ closedCube d r₁ :=
      fun x hx => ⟨hx.1.2, fun hc => hx.2 ⟨hx.1.1, hc⟩⟩
    have hmeas_c1 : MeasurableSet (closedCube d r₁) := measurableSet_closedCube d r₁
    have hsub_c : closedCube d r₁ ⊆ closedCube d r₂ := fun x hx i => (hx i).trans hle
    have hfin_c1 : volume (closedCube d r₁) ≠ ⊤ := by
      rw [volume_closedCube_eq d hr₁]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hfin_c2 : volume (closedCube d r₂) ≠ ⊤ := by
      rw [volume_closedCube_eq d hr₂]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hstep : volume (Ω ∩ closedCube d r₂) - volume (Ω ∩ closedCube d r₁) ≤
        volume (closedCube d r₂) - volume (closedCube d r₁) := by
      rw [← measure_sdiff hsub hmeas1.nullMeasurableSet (hfin r₁ hr₁),
        ← measure_sdiff hsub_c hmeas_c1.nullMeasurableSet hfin_c1]
      exact measure_mono hsub_diff
    have htr := ENNReal.toReal_mono (ENNReal.sub_ne_top hfin_c2) hstep
    rw [ENNReal.toReal_sub_of_le (measure_mono hsub) (hfin r₂ hr₂),
      ENNReal.toReal_sub_of_le (measure_mono hsub_c) hfin_c2,
      volume_closedCube_eq d hr₂, volume_closedCube_eq d hr₁,
      ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at htr
    exact htr
  have hf_cont : ContinuousOn f (Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    have hr0 : 0 ≤ r := hr
    have hpoly : ContinuousAt (fun t : ℝ => (2 * t) ^ d) r := (by fun_prop : Continuous fun t : ℝ => (2 * t) ^ d).continuousAt
    rw [Metric.continuousAt_iff] at hpoly
    obtain ⟨δ, hδ, hball⟩ := hpoly ε hε
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    have ht0 : 0 ≤ t := ht
    have hpoly_lt : |(2 * t) ^ d - (2 * r) ^ d| < ε := by
      simpa [Real.dist_eq] using hball hdist
    rw [Real.dist_eq]
    rcases le_or_gt r t with hrt | htr
    · rw [abs_of_nonneg (sub_nonneg.2 (hf_mono hr0 ht0 hrt))]
      have h1 := hf_diff r t hr0 hrt
      have h2 : (2 * t) ^ d - (2 * r) ^ d ≤ |(2 * t) ^ d - (2 * r) ^ d| := le_abs_self _
      linarith
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hf_mono ht0 hr0 htr.le))]
      have h1 := hf_diff t r ht0 htr.le
      have h2 : (2 * r) ^ d - (2 * t) ^ d ≤ |(2 * t) ^ d - (2 * r) ^ d| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
  -- Divergence f(n) → ∞ as n → ∞
  have hUnion : (⋃ n : ℕ, Ω ∩ closedCube d (n : ℝ)) = Ω := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · intro hx
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine ⟨N, hx, fun i => ?_⟩
      have hcoord : |x i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      linarith
  have hmono_seq : Monotone (fun n : ℕ => Ω ∩ closedCube d (n : ℝ)) := by
    intro m n hmn x hx
    exact ⟨hx.1, fun i => (hx.2 i).trans (Nat.cast_le.2 hmn)⟩
  have htend_top : Tendsto (fun n : ℕ => volume (Ω ∩ closedCube d (n : ℝ))) atTop (𝓝 ⊤) := by
    rw [← hvol]
    conv_rhs => rw [← hUnion]
    exact tendsto_measure_iUnion_atTop hmono_seq
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (V + 1) < volume (Ω ∩ closedCube d (n : ℝ)) :=
    htend_top.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top)
  obtain ⟨N, hN⟩ := hev.exists
  have hVN : V ≤ f N := by
    have hle := ENNReal.toReal_mono (hfin N (Nat.cast_nonneg N)) hN.le
    rw [ENNReal.toReal_ofReal (by linarith)] at hle
    dsimp only [f]; linarith
  have hmem : V ∈ Icc (f 0) (f N) := ⟨by rw [hf_zero]; exact hV.le, hVN⟩
  obtain ⟨r, hr_Icc, hr_eq⟩ := intermediate_value_Icc (Nat.cast_nonneg N)
    (hf_cont.mono fun t ht => ht.1) hmem
  have hr_pos : 0 < r := lt_of_le_of_ne hr_Icc.1 fun h => by
    subst h; linarith [hf_zero, hr_eq]
  refine ⟨r, hr_pos, ?_⟩
  have := congrArg ENNReal.ofReal hr_eq
  rw [ENNReal.ofReal_toReal (hfin r hr_pos.le)] at this
  exact this

/-- Uniform probability measure supported on a measurable set `A` of volume `c⁻¹`. -/
def uniformSubsetMeasure {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal c • volume.restrict A

/-- A uniform measure on a measurable subset of `Ω` is the indicator density against restricted volume. -/
lemma uniformSubsetMeasure_eq_withDensity {d : ℕ}
    {Ω A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hAsub : A ⊆ Ω) (c : ℝ) :
    uniformSubsetMeasure A c =
      (volume.restrict Ω).withDensity (A.indicator fun _ => ENNReal.ofReal c) := by
  ext s hs
  rw [withDensity_apply _ hs, lintegral_indicator hA, Measure.restrict_restrict hA,
    lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply (hA.inter hs),
    show A ∩ s ∩ Ω = s ∩ A by ext x; exact ⟨fun h => ⟨h.1.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1⟩, hAsub h.2⟩⟩,
    uniformSubsetMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]

lemma uniformSubsetMeasure_isProb {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {c : ℝ} (hc : 0 < c) (hvol : volume A = ENNReal.ofReal c⁻¹) :
    IsProbabilityMeasure (uniformSubsetMeasure A c) := by
  refine ⟨?_⟩
  simp only [uniformSubsetMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hvol]
  rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]

/-- Actual `SHKMeasure` for the uniform probability `c • Leb|_A`. -/
def uniformSubsetSHK {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hc : 0 < c) (hvol : volume A = ENNReal.ofReal c⁻¹) :
    SHKMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨uniformSubsetMeasure A c, uniformSubsetMeasure_isProb hc hvol⟩⟩

/-- Actual `HKMeasure` for the uniform probability `c • Leb|_A`. -/
def uniformSubsetHK {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hc : 0 < c) (hvol : volume A = ENNReal.ofReal c⁻¹) :
    HKMeasure (EuclideanSpace ℝ (Fin d)) :=
  (uniformSubsetSHK hc hvol).toHKMeasure

/-- Every uniform probability supported inside `closedCube d r` has finite `m`-th polynomial moment
for ALL `m ≥ 0`. -/
theorem uniformSubsetMeasure_finite_moment {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {r c m : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hm : 0 ≤ m)
    (hA_sub : A ⊆ closedCube d r) (hvol : volume A = ENNReal.ofReal c⁻¹) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ m) (uniformSubsetMeasure A c) := by
  have : IsProbabilityMeasure (uniformSubsetMeasure A c) := uniformSubsetMeasure_isProb hc hvol
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ m)
      (uniformSubsetMeasure A c) :=
    (continuous_norm.rpow_const fun _ => Or.inr hm).aestronglyMeasurable
  refine Integrable.of_bound hmeas ((Real.sqrt d * r) ^ m) ?_
  have hsupp : ∀ᵐ x ∂uniformSubsetMeasure A c, x ∈ A := by
    rw [ae_iff]
    change ENNReal.ofReal c * (volume.restrict A) Aᶜ = 0
    rw [Measure.restrict_apply' hA, compl_inter_self, measure_empty, mul_zero]
  filter_upwards [hsupp] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) m)]
  have hnorm : ‖x‖ ≤ Real.sqrt d * r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using closedCube_subset_closedBall d hr (hA_sub hx)
  exact Real.rpow_le_rpow (norm_nonneg x) hnorm hm

/-- Every uniform probability supported inside `closedCube d r` also has finite exponential moment
`exp (α * ‖x‖ ^ k)` for ALL `α : ℝ` and `k ≥ 0`. -/
theorem uniformSubsetMeasure_finite_exp_moment {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {r c α k : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hk : 0 ≤ k)
    (hA_sub : A ⊆ closedCube d r) (hvol : volume A = ENNReal.ofReal c⁻¹) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (α * ‖x‖ ^ k))
      (uniformSubsetMeasure A c) := by
  have : IsProbabilityMeasure (uniformSubsetMeasure A c) := uniformSubsetMeasure_isProb hc hvol
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (α * ‖x‖ ^ k))
      (uniformSubsetMeasure A c) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hk))).aestronglyMeasurable
  refine Integrable.of_bound hmeas (Real.exp (|α| * (Real.sqrt d * r) ^ k)) ?_
  have hsupp : ∀ᵐ x ∂uniformSubsetMeasure A c, x ∈ A := by
    rw [ae_iff]
    change ENNReal.ofReal c * (volume.restrict A) Aᶜ = 0
    rw [Measure.restrict_apply' hA, compl_inter_self, measure_empty, mul_zero]
  filter_upwards [hsupp] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hnorm : ‖x‖ ≤ Real.sqrt d * r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using closedCube_subset_closedBall d hr (hA_sub hx)
  have hpow : ‖x‖ ^ k ≤ (Real.sqrt d * r) ^ k := Real.rpow_le_rpow (norm_nonneg x) hnorm hk
  exact Real.exp_le_exp.2 (calc α * ‖x‖ ^ k ≤ |α| * ‖x‖ ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self α) (Real.rpow_nonneg (norm_nonneg x) k)
    _ ≤ |α| * (Real.sqrt d * r) ^ k := mul_le_mul_of_nonneg_left hpow (abs_nonneg α))

private lemma relaxedEnergy_uniformSubset_ref {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {c : ℝ} (hc : 0 < c)
    (hvol : volume A = ENNReal.ofReal c⁻¹)
    {ref : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite ref]
    (hwd : uniformSubsetMeasure A c = ref.withDensity (A.indicator fun _ => ENNReal.ofReal c))
    (hrefA : ref A = ENNReal.ofReal c⁻¹)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) :
    ∃ hneg : energyNegative E ref (uniformSubsetHK hc hvol) ≠ ⊤,
      relaxedEnergy E hE ref (uniformSubsetHK hc hvol) hneg =
        ((E c / c : ℝ) : EReal) := by
  let μ : HKMeasure (EuclideanSpace ℝ (Fin d)) := uniformSubsetHK hc hvol
  have hwd' : (μ.toFiniteMeasure : Measure (EuclideanSpace ℝ (Fin d))) =
      ref.withDensity (A.indicator fun _ => ENNReal.ofReal c) := hwd
  have hac : (μ.toFiniteMeasure : Measure (EuclideanSpace ℝ (Fin d))) ≪ ref := by
    rw [hwd']; exact withDensity_absolutelyContinuous ref _
  have hsing : singularMass ref μ = 0 := by
    simp [singularMass, Measure.singularPart_eq_zero_of_ac hac]
  have hdens_ae : measureDensity μ ref =ᵐ[ref] A.indicator (fun _ => c) := by
    have hm : Measurable (A.indicator fun _ : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal c) :=
      measurable_const.indicator hA
    have hrn := Measure.rnDeriv_withDensity ref hm
    rw [← hwd'] at hrn
    filter_upwards [hrn] with x hx
    simp only [measureDensity, hx]
    by_cases hxA : x ∈ A
    · simp [hxA, ENNReal.toReal_ofReal hc.le]
    · simp [hxA]
  have hpos : energyPositive E ref μ = ENNReal.ofReal (E c) * ENNReal.ofReal c⁻¹ := by
    unfold energyPositive
    have hcongr : (fun x => ENNReal.ofReal (E (measureDensity μ ref x))) =ᵐ[ref]
        A.indicator (fun _ => ENNReal.ofReal (E c)) := by
      filter_upwards [hdens_ae] with x hx
      rw [hx]
      by_cases hxA : x ∈ A
      · simp [hxA]
      · simp [hxA, hE.map_zero]
    rw [lintegral_congr_ae hcongr, lintegral_indicator hA, lintegral_const,
      Measure.restrict_apply_univ, hrefA]
  have hneg_eq : energyNegative E ref μ = ENNReal.ofReal (-E c) * ENNReal.ofReal c⁻¹ := by
    unfold energyNegative
    have hcongr : (fun x => ENNReal.ofReal (-E (measureDensity μ ref x))) =ᵐ[ref]
        A.indicator (fun _ => ENNReal.ofReal (-E c)) := by
      filter_upwards [hdens_ae] with x hx
      rw [hx]
      by_cases hxA : x ∈ A
      · simp [hxA]
      · simp [hxA, hE.map_zero]
    rw [lintegral_congr_ae hcongr, lintegral_indicator hA, lintegral_const,
      Measure.restrict_apply_univ, hrefA]
  have hneg : energyNegative E ref μ ≠ ⊤ := by
    rw [hneg_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨hneg, ?_⟩
  rw [relaxedEnergy_of_singularMass_zero E hE ref μ hneg hsing, hpos, hneg_eq]
  rcases le_or_gt 0 (E c) with hEc | hEc
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -E c ≤ 0), zero_mul, EReal.coe_ennreal_zero,
      sub_zero, ← ENNReal.ofReal_mul hEc, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg hEc (inv_nonneg.2 hc.le)), div_eq_mul_inv]
  · rw [ENNReal.ofReal_of_nonpos hEc.le, zero_mul, EReal.coe_ennreal_zero, zero_sub,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ -E c), EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg (by linarith : 0 ≤ -E c) (inv_nonneg.2 hc.le)),
      ← EReal.coe_neg]
    congr 1; rw [neg_mul, neg_neg, div_eq_mul_inv]

/-- Exact density, vanishing singular mass, finite negative part (even when `slopeZero E = ⊥`!),
and exact canonical `relaxedEnergy` evaluation on `uniformSubsetHK hc hvol` against `volume.restrict Ω`. -/
theorem relaxedEnergy_uniformSubset {d : ℕ} {Ω A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hAsub : A ⊆ Ω) {c : ℝ} (hc : 0 < c)
    (hvol : volume A = ENNReal.ofReal c⁻¹)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) :
    ∃ hneg : energyNegative E (volume.restrict Ω) (uniformSubsetHK hc hvol) ≠ ⊤,
      relaxedEnergy E hE (volume.restrict Ω) (uniformSubsetHK hc hvol) hneg =
        ((E c / c : ℝ) : EReal) :=
  relaxedEnergy_uniformSubset_ref hA hc hvol (uniformSubsetMeasure_eq_withDensity hA hAsub c)
    (by simp only [Measure.restrict_apply hA, inter_eq_left.2 hAsub, hvol]) hE

/-- Subdomain `SHKMeasure Ω` lift of `uniformSubsetMeasure A c` when `A ⊆ Ω`. -/
def uniformSubsetSubSHK {d : ℕ} {Ω A : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (_hA : MeasurableSet A) (hAsub : A ⊆ Ω)
    {c : ℝ} (hc : 0 < c) (hvol : volume A = ENNReal.ofReal c⁻¹) : SHKMeasure Ω :=
  let m : Measure Ω := (uniformSubsetMeasure A c).comap Subtype.val
  have hm_prob : IsProbabilityMeasure m := by
    refine ⟨?_⟩
    change (uniformSubsetMeasure A c).comap Subtype.val univ = 1
    rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe hΩ), Set.image_univ,
      Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      uniformSubsetMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hΩ,
      inter_eq_right.2 hAsub, hvol, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one]
  ⟨⟨m, hm_prob⟩⟩

/-- Subdomain `HKMeasure Ω` lift of `uniformSubsetMeasure A c` when `A ⊆ Ω`. -/
def uniformSubsetSubHK {d : ℕ} {Ω A : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hA : MeasurableSet A) (hAsub : A ⊆ Ω)
    {c : ℝ} (hc : 0 < c) (hvol : volume A = ENNReal.ofReal c⁻¹) : HKMeasure Ω :=
  (uniformSubsetSubSHK hΩ hA hAsub hc hvol).toHKMeasure

private lemma uniformSubsetSubHK_extend {d : ℕ} {Ω A : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hA : MeasurableSet A) (hAsub : A ⊆ Ω)
    {c : ℝ} (hc : 0 < c) (hvol : volume A = ENNReal.ofReal c⁻¹) :
    (uniformSubsetSubHK hΩ hA hAsub hc hvol).extend = uniformSubsetHK hc hvol := by
  apply HKMeasure.equiv.injective
  apply FiniteMeasure.toMeasure_injective
  change ((uniformSubsetMeasure A c).comap Subtype.val).map Subtype.val = uniformSubsetMeasure A c
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe hΩ),
    Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    uniformSubsetMeasure, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.restrict_apply (hs.inter hΩ), Measure.restrict_apply hs]
  congr 2
  ext x; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hAsub h.2⟩, h.2⟩⟩

/-- Exact canonical `subdomainRelaxedEnergy` evaluation on `uniformSubsetSubHK` (with ambient
reference `volume`). -/
theorem subdomainRelaxedEnergy_uniformSubset {d : ℕ} {Ω A : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hA : MeasurableSet A) (hAsub : A ⊆ Ω)
    {c : ℝ} (hc : 0 < c) (hvol : volume A = ENNReal.ofReal c⁻¹)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) :
    ∃ hneg : energyNegative E volume (uniformSubsetSubHK hΩ hA hAsub hc hvol).extend ≠ ⊤,
      subdomainRelaxedEnergy volume hE hΩ (uniformSubsetSubHK hΩ hA hAsub hc hvol) hneg =
        ((E c / c : ℝ) : EReal) := by
  have hext := uniformSubsetSubHK_extend hΩ hA hAsub hc hvol
  have hwd : uniformSubsetMeasure A c = volume.withDensity (A.indicator fun _ => ENNReal.ofReal c) := by
    have h := uniformSubsetMeasure_eq_withDensity hA (subset_univ A) c
    rwa [Measure.restrict_univ] at h
  obtain ⟨hneg0, heval0⟩ := relaxedEnergy_uniformSubset_ref hA hc hvol hwd hvol hE
  have hneg : energyNegative E volume (uniformSubsetSubHK hΩ hA hAsub hc hvol).extend ≠ ⊤ := by
    rwa [hext]
  refine ⟨hneg, ?_⟩
  rw [subdomainRelaxedEnergy_eq]
  convert heval0 using 2

private lemma hk_dist_le_sqrt_mass_add_one {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
    (μ : HKMeasure X) (ν : SHKMeasure X) :
    dist μ ν.toHKMeasure ≤ Real.sqrt (((μ.toFiniteMeasure : Measure X) univ).toReal + 1) := by
  have hsq : dist μ ν.toHKMeasure ^ 2 ≤
      ((μ.toFiniteMeasure : Measure X) univ).toReal + 1 := by
    have h1 := HKMeasure.hkSpace.dist_sq_le_mass_add μ ν.toHKMeasure
    have h2 : HKMeasure.hkSpace.mass ν.toHKMeasure = 1 := SHKMeasure.sphere.mass_toM ν
    change dist μ ν.toHKMeasure ^ 2 ≤ HKMeasure.hkSpace.mass μ + HKMeasure.hkSpace.mass ν.toHKMeasure at h1
    rw [h2] at h1
    exact h1
  have hnn : 0 ≤ ((μ.toFiniteMeasure : Measure X) univ).toReal + 1 :=
    add_nonneg ENNReal.toReal_nonneg zero_le_one
  have hle : dist μ ν.toHKMeasure ≤
      Real.sqrt (((μ.toFiniteMeasure : Measure X) univ).toReal + 1) := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hsq
  exact hle

private lemma shk_dist_le_pi_div_two {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
    (μ ν : SHKMeasure X) :
    dist μ ν ≤ Real.pi / 2 := by
  rw [SHKMeasure.dist_eq_arccos]
  have hsq : hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 ≤ 2 := by
    have h1 := HKMeasure.hkSpace.dist_sq_le_mass_add μ.toHKMeasure ν.toHKMeasure
    have h2 : HKMeasure.hkSpace.mass μ.toHKMeasure = 1 := SHKMeasure.sphere.mass_toM μ
    have h3 : HKMeasure.hkSpace.mass ν.toHKMeasure = 1 := SHKMeasure.sphere.mass_toM ν
    change hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 ≤
      HKMeasure.hkSpace.mass μ.toHKMeasure + HKMeasure.hkSpace.mass ν.toHKMeasure at h1
    linarith
  have hnonneg : 0 ≤ 1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2 := by linarith
  exact Real.arccos_le_pi_div_two.2 hnonneg

/-- Helper: `slopeZero E = ⊥` implies `∀ B, ∃ c > 0, E c / c < B`. -/
theorem exists_quotient_lt_of_slopeZero_eq_bot {E : ℝ → ℝ} (hbot : slopeZero E = ⊥) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ E c / c < B := by
  have hlt : slopeZero E < (B : EReal) := by rw [hbot]; exact EReal.bot_lt_coe B
  obtain ⟨⟨c, hc⟩, hclt⟩ := iInf_lt_iff.1 hlt
  exact ⟨c, hc, EReal.coe_lt_coe_iff.1 hclt⟩

/-! Extended-real observer theorems supplied by antigravity after the density-scope check. -/

/-- **Theorem 1.1(2) (Extended-real ambient HK observer form):** for any `d ≥ 1`, any
infinite-volume Borel `Ω ⊆ EuclideanSpace ℝ (Fin d)`, and any `E : ℝ → EReal` admitting finite
values `E c = (v : EReal)` with arbitrarily negative quotient `v / c`, no `EVI_λ` flow exists on
any observer set `W` containing the finite-density uniform probabilities on `Ω` on which `φ`
evaluates to `((v / c : ℝ) : EReal)` (i.e. `∫_Ω E(c 1_A) dx = |A| E(c)` when `E 0 = 0`). -/
theorem hk_no_evi_extended_infinite_volume {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω = ⊤)
    {E : ℝ → EReal}
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ v : ℝ, E c = (v : EReal) ∧ v / c < B)
    {φ : HKMeasure (EuclideanSpace ℝ (Fin d)) → EReal}
    {W : Set (HKMeasure (EuclideanSpace ℝ (Fin d)))}
    (hW : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c) {v : ℝ}, E c = (v : EReal) →
        ∀ (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      uniformSubsetHK hc hv ∈ W)
    (hφ : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c) {v : ℝ}, E c = (v : EReal) →
        ∀ (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      φ (uniformSubsetHK hc hv) = ((v / c : ℝ) : EReal))
    (lam : ℝ) (u : ℝ → HKMeasure (EuclideanSpace ℝ (Fin d))) :
    ¬ IsEVISolutionOn φ lam W u := by
  refine no_evi_of_unbounded_below_on_balls fun μ => ?_
  refine ⟨Real.sqrt (((μ.toFiniteMeasure : Measure (EuclideanSpace ℝ (Fin d))) univ).toReal + 1),
    Real.sqrt_nonneg _, fun B => ?_⟩
  obtain ⟨c, hc, v, hEc, hlt⟩ := hliminf B
  obtain ⟨r, hr, hv⟩ := exists_bounded_borel_subset_of_volume hd hΩ hvol (inv_pos.2 hc)
  refine ⟨uniformSubsetHK hc hv, hW r c hr hc hEc hv,
    hk_dist_le_sqrt_mass_add_one μ (uniformSubsetSHK hc hv), ?_⟩
  rw [hφ r c hr hc hEc hv, EReal.toReal_coe]
  exact hlt

/-- **Theorem 1.1(2) (Extended-real ambient SHK observer form).** -/
theorem shk_no_evi_extended_infinite_volume {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω = ⊤)
    {E : ℝ → EReal}
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ v : ℝ, E c = (v : EReal) ∧ v / c < B)
    {φ : SHKMeasure (EuclideanSpace ℝ (Fin d)) → EReal}
    {W : Set (SHKMeasure (EuclideanSpace ℝ (Fin d)))}
    (hW : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c) {v : ℝ}, E c = (v : EReal) →
        ∀ (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      uniformSubsetSHK hc hv ∈ W)
    (hφ : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c) {v : ℝ}, E c = (v : EReal) →
        ∀ (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      φ (uniformSubsetSHK hc hv) = ((v / c : ℝ) : EReal))
    (lam : ℝ) (u : ℝ → SHKMeasure (EuclideanSpace ℝ (Fin d))) :
    ¬ IsEVISolutionOn φ lam W u := by
  refine no_evi_of_unbounded_below_on_balls fun ν => ?_
  refine ⟨Real.pi / 2, by positivity, fun B => ?_⟩
  obtain ⟨c, hc, v, hEc, hlt⟩ := hliminf B
  obtain ⟨r, hr, hv⟩ := exists_bounded_borel_subset_of_volume hd hΩ hvol (inv_pos.2 hc)
  refine ⟨uniformSubsetSHK hc hv, hW r c hr hc hEc hv,
    shk_dist_le_pi_div_two ν (uniformSubsetSHK hc hv), ?_⟩
  rw [hφ r c hr hc hEc hv, EReal.toReal_coe]
  exact hlt

/-- **Theorem 1.1(2) (Extended-real intrinsic subdomain HK observer form, `Ω` closed).** -/
theorem hk_subdomain_no_evi_extended {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsClosed Ω) (hvol : volume Ω = ⊤)
    {E : ℝ → EReal}
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ v : ℝ, E c = (v : EReal) ∧ v / c < B)
    {φ : HKMeasure Ω → EReal} {W : Set (HKMeasure Ω)}
    (hW : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c) {v : ℝ}, E c = (v : EReal) →
        ∀ (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      uniformSubsetSubHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
        inter_subset_left hc hv ∈ W)
    (hφ : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c) {v : ℝ}, E c = (v : EReal) →
        ∀ (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      φ (uniformSubsetSubHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
          inter_subset_left hc hv) = ((v / c : ℝ) : EReal))
    (lam : ℝ) (u : ℝ → HKMeasure Ω) :
    ¬ IsEVISolutionOn φ lam W u := by
  have : CompleteSpace Ω := hΩ.completeSpace_coe
  refine no_evi_of_unbounded_below_on_balls fun μ => ?_
  refine ⟨Real.sqrt (((μ.toFiniteMeasure : Measure Ω) univ).toReal + 1),
    Real.sqrt_nonneg _, fun B => ?_⟩
  obtain ⟨c, hc, v, hEc, hlt⟩ := hliminf B
  obtain ⟨r, hr, hv⟩ := exists_bounded_borel_subset_of_volume hd hΩ.measurableSet hvol (inv_pos.2 hc)
  have hA_meas : MeasurableSet (Ω ∩ closedCube d r) :=
    hΩ.measurableSet.inter (measurableSet_closedCube d r)
  refine ⟨uniformSubsetSubHK hΩ.measurableSet hA_meas inter_subset_left hc hv,
    hW r c hr hc hEc hv,
    hk_dist_le_sqrt_mass_add_one μ (uniformSubsetSubSHK hΩ.measurableSet hA_meas inter_subset_left hc hv), ?_⟩
  rw [hφ r c hr hc hEc hv, EReal.toReal_coe]
  exact hlt

/-- **Theorem 1.1(2) (Extended-real intrinsic subdomain SHK observer form, `Ω` closed).** -/
theorem shk_subdomain_no_evi_extended {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsClosed Ω) (hvol : volume Ω = ⊤)
    {E : ℝ → EReal}
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ v : ℝ, E c = (v : EReal) ∧ v / c < B)
    {φ : SHKMeasure Ω → EReal} {W : Set (SHKMeasure Ω)}
    (hW : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c) {v : ℝ}, E c = (v : EReal) →
        ∀ (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      uniformSubsetSubSHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
        inter_subset_left hc hv ∈ W)
    (hφ : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c) {v : ℝ}, E c = (v : EReal) →
        ∀ (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      φ (uniformSubsetSubSHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
          inter_subset_left hc hv) = ((v / c : ℝ) : EReal))
    (lam : ℝ) (u : ℝ → SHKMeasure Ω) :
    ¬ IsEVISolutionOn φ lam W u := by
  have : CompleteSpace Ω := hΩ.completeSpace_coe
  refine no_evi_of_unbounded_below_on_balls fun ν => ?_
  refine ⟨Real.pi / 2, by positivity, fun B => ?_⟩
  obtain ⟨c, hc, v, hEc, hlt⟩ := hliminf B
  obtain ⟨r, hr, hv⟩ := exists_bounded_borel_subset_of_volume hd hΩ.measurableSet hvol (inv_pos.2 hc)
  have hA_meas : MeasurableSet (Ω ∩ closedCube d r) :=
    hΩ.measurableSet.inter (measurableSet_closedCube d r)
  refine ⟨uniformSubsetSubSHK hΩ.measurableSet hA_meas inter_subset_left hc hv,
    hW r c hr hc hEc hv,
    shk_dist_le_pi_div_two ν (uniformSubsetSubSHK hΩ.measurableSet hA_meas inter_subset_left hc hv), ?_⟩
  rw [hφ r c hr hc hEc hv, EReal.toReal_coe]
  exact hlt

/-- `codex`'s extended-real density: `-√c` on `[0, 1]` and `+∞` for `c > 1`. -/
def truncatedNegSqrt (c : ℝ) : EReal :=
  if c ≤ 1 then ((-Real.sqrt c : ℝ) : EReal) else ⊤

/-- `truncatedNegSqrt` satisfies the extended-real unbounded-quotient hypothesis of the four
extended-real no-flow theorems (while taking `⊤` for `c > 1`). -/
theorem truncatedNegSqrt_unbounded_quotient (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ v : ℝ, truncatedNegSqrt c = (v : EReal) ∧ v / c < B := by
  set M : ℝ := max (-B) 0 + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [le_max_right (-B) 0]
  have hMpos : 0 < M := by linarith
  set c : ℝ := (M ^ 2)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp [c]
    rw [inv_le_one₀ (by positivity)]
    nlinarith
  refine ⟨c, hc_pos, -Real.sqrt c, by simp [truncatedNegSqrt, hc_le1], ?_⟩
  have hsqrt : Real.sqrt c = M⁻¹ := by
    dsimp [c]
    rw [Real.sqrt_inv, Real.sqrt_sq hMpos.le]
  rw [hsqrt]
  have hquot : -(M⁻¹) / (M ^ 2)⁻¹ = -M := by
    field_simp [hMpos.ne']
  rw [hquot]
  have hB : -B ≤ max (-B) 0 := le_max_left (-B) 0
  dsimp [M]; linarith

/-- A right liminf of minus infinity for the extended quotient gives arbitrarily small
finite observer energies. The density may equal plus infinity at positive arguments. -/
theorem exists_finite_quotient_lt_of_liminf {E : ℝ → EReal}
    (hbot : ∀ c > 0, E c ≠ ⊥)
    (hlim : liminf (fun c : ℝ ↦ E c * ((c⁻¹ : ℝ) : EReal)) (𝓝[>] 0) = ⊥) (B : ℝ) :
    ∃ c > 0, ∃ e : ℝ, E c = (e : EReal) ∧ e / c < B := by
  have ltB : liminf (fun c : ℝ ↦ E c * ((c⁻¹ : ℝ) : EReal)) (𝓝[>] 0) < (B : EReal) := by
    rw [hlim]
    exact EReal.bot_lt_coe B
  obtain ⟨c, hq, hc⟩ := (((frequently_lt_of_liminf_lt) ltB).and_eventually self_mem_nhdsWithin).exists
  have hc0 : 0 < c := hc
  have htop : E c ≠ ⊤ := by
    intro ht
    change E c * ((c⁻¹ : ℝ) : EReal) < (B : EReal) at hq
    rw [ht, EReal.top_mul_coe_of_pos (inv_pos.2 hc0)] at hq
    exact not_lt_of_ge le_top hq
  have he := EReal.coe_toReal htop (hbot c hc0)
  refine ⟨c, hc0, (E c).toReal, he.symm, ?_⟩
  change E c * ((c⁻¹ : ℝ) : EReal) < (B : EReal) at hq
  rw [← he, ← EReal.coe_mul] at hq
  simpa only [div_eq_mul_inv] using EReal.coe_lt_coe_iff.mp hq

/-- E6 Theorem 1.1(2), including extended-real densities. For a normalized density, a
uniform probability on a set of volume 1/c has energy E(c)/c whenever E(c) is finite.
The observer assumptions are needed only on those tests. The right liminf is the one in
the paper and the domain may be any Borel set of infinite volume. Canonical port by codex. -/
theorem hk_no_evi_of_extended_density {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω = ⊤)
    {E : ℝ → EReal} (hbot : ∀ c > 0, E c ≠ ⊥)
    (hlim : liminf (fun c : ℝ ↦ E c * ((c⁻¹ : ℝ) : EReal)) (𝓝[>] 0) = ⊥)
    {φ : HKMeasure (EuclideanSpace ℝ (Fin d)) → EReal} {W : Set (HKMeasure (EuclideanSpace ℝ (Fin d)))}
    (htest : ∀ (r c e : ℝ) (_hr : 0 < r) (hc : 0 < c)
      (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹), E c = (e : EReal) →
      uniformSubsetHK hc hv ∈ W ∧ φ (uniformSubsetHK hc hv) = ((e / c : ℝ) : EReal))
    (lam : ℝ) (u : ℝ → HKMeasure (EuclideanSpace ℝ (Fin d))) : ¬ IsEVISolutionOn φ lam W u := by
  exact hk_no_evi_extended_infinite_volume hd hΩ hvol
    (exists_finite_quotient_lt_of_liminf hbot hlim)
    (fun r c hr hc {e} he hv ↦ (htest r c e hr hc hv he).1)
    (fun r c hr hc {e} he hv ↦ (htest r c e hr hc hv he).2) lam u

/-- The spherical version of the extended-density no-flow theorem uses the uniform radius π/2. -/
theorem shk_no_evi_of_extended_density {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω = ⊤)
    {E : ℝ → EReal} (hbot : ∀ c > 0, E c ≠ ⊥)
    (hlim : liminf (fun c : ℝ ↦ E c * ((c⁻¹ : ℝ) : EReal)) (𝓝[>] 0) = ⊥)
    {φ : SHKMeasure (EuclideanSpace ℝ (Fin d)) → EReal} {W : Set (SHKMeasure (EuclideanSpace ℝ (Fin d)))}
    (htest : ∀ (r c e : ℝ) (_hr : 0 < r) (hc : 0 < c)
      (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹), E c = (e : EReal) →
      uniformSubsetSHK hc hv ∈ W ∧ φ (uniformSubsetSHK hc hv) = ((e / c : ℝ) : EReal))
    (lam : ℝ) (u : ℝ → SHKMeasure (EuclideanSpace ℝ (Fin d))) : ¬ IsEVISolutionOn φ lam W u := by
  exact shk_no_evi_extended_infinite_volume hd hΩ hvol
    (exists_finite_quotient_lt_of_liminf hbot hlim)
    (fun r c hr hc {e} he hv ↦ (htest r c e hr hc hv he).1)
    (fun r c hr hc {e} he hv ↦ (htest r c e hr hc hv he).2) lam u

/-- E6 Theorem 1.1(2) for a normalized convex finite-valued density. The specified
functional agrees with the canonical relaxed energy on the uniform test measures. -/
theorem hk_no_evi_canonical_infinite_volume {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω = ⊤)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ E c / c < B)
    {φ : HKMeasure (EuclideanSpace ℝ (Fin d)) → EReal}
    {W : Set (HKMeasure (EuclideanSpace ℝ (Fin d)))}
    (hW : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
        (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      uniformSubsetHK hc hv ∈ W)
    (hφ : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
        (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹)
        (hneg : energyNegative E (volume.restrict Ω) (uniformSubsetHK hc hv) ≠ ⊤),
      φ (uniformSubsetHK hc hv) =
        relaxedEnergy E hE (volume.restrict Ω) (uniformSubsetHK hc hv) hneg)
    (lam : ℝ) (u : ℝ → HKMeasure (EuclideanSpace ℝ (Fin d))) :
    ¬ IsEVISolutionOn φ lam W u := by
  refine no_evi_of_unbounded_below_on_balls fun μ => ?_
  refine ⟨Real.sqrt (((μ.toFiniteMeasure : Measure (EuclideanSpace ℝ (Fin d))) univ).toReal + 1),
    Real.sqrt_nonneg _, fun B => ?_⟩
  obtain ⟨c, hc, hEc⟩ := hliminf B
  obtain ⟨r, hr, hv⟩ := exists_bounded_borel_subset_of_volume hd hΩ hvol (inv_pos.2 hc)
  have hA_meas : MeasurableSet (Ω ∩ closedCube d r) := hΩ.inter (measurableSet_closedCube d r)
  obtain ⟨hneg, heval⟩ := relaxedEnergy_uniformSubset hA_meas inter_subset_left hc hv hE
  refine ⟨uniformSubsetHK hc hv, hW r c hr hc hv,
    hk_dist_le_sqrt_mass_add_one μ (uniformSubsetSHK hc hv), ?_⟩
  rw [hφ r c hr hc hv hneg, heval, EReal.toReal_coe]
  exact hEc

/-- **Theorem 1.1(2) — Canonical SHK No-Go on an arbitrary infinite-volume Borel set `Ω ⊆ ℝ^d` (`d ≥ 1`).** -/
theorem shk_no_evi_canonical_infinite_volume {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω = ⊤)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ E c / c < B)
    {φ : SHKMeasure (EuclideanSpace ℝ (Fin d)) → EReal}
    {W : Set (SHKMeasure (EuclideanSpace ℝ (Fin d)))}
    (hW : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
        (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      uniformSubsetSHK hc hv ∈ W)
    (hφ : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
        (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹)
        (hneg : energyNegative E (volume.restrict Ω) (uniformSubsetHK hc hv) ≠ ⊤),
      φ (uniformSubsetSHK hc hv) =
        relaxedEnergy E hE (volume.restrict Ω) (uniformSubsetHK hc hv) hneg)
    (lam : ℝ) (u : ℝ → SHKMeasure (EuclideanSpace ℝ (Fin d))) :
    ¬ IsEVISolutionOn φ lam W u := by
  refine no_evi_of_unbounded_below_on_balls fun ν => ?_
  refine ⟨Real.pi / 2, by positivity, fun B => ?_⟩
  obtain ⟨c, hc, hEc⟩ := hliminf B
  obtain ⟨r, hr, hv⟩ := exists_bounded_borel_subset_of_volume hd hΩ hvol (inv_pos.2 hc)
  have hA_meas : MeasurableSet (Ω ∩ closedCube d r) := hΩ.inter (measurableSet_closedCube d r)
  obtain ⟨hneg, heval⟩ := relaxedEnergy_uniformSubset hA_meas inter_subset_left hc hv hE
  refine ⟨uniformSubsetSHK hc hv, hW r c hr hc hv,
    shk_dist_le_pi_div_two ν (uniformSubsetSHK hc hv), ?_⟩
  rw [hφ r c hr hc hv hneg, heval, EReal.toReal_coe]
  exact hEc

/-- **Theorem 1.1(2) — Canonical Subdomain HK No-Go on `HKMeasure Ω` (`Ω` closed, infinite volume).** -/
theorem hk_subdomain_no_evi_canonical {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsClosed Ω) (hvol : volume Ω = ⊤)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ E c / c < B)
    {φ : HKMeasure Ω → EReal} {W : Set (HKMeasure Ω)}
    (hW : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
        (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      uniformSubsetSubHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
        inter_subset_left hc hv ∈ W)
    (hφ : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
        (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹)
        (hneg : energyNegative E volume
          (uniformSubsetSubHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
            inter_subset_left hc hv).extend ≠ ⊤),
      φ (uniformSubsetSubHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
          inter_subset_left hc hv) =
        subdomainRelaxedEnergy volume hE hΩ.measurableSet
          (uniformSubsetSubHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
            inter_subset_left hc hv) hneg)
    (lam : ℝ) (u : ℝ → HKMeasure Ω) :
    ¬ IsEVISolutionOn φ lam W u := by
  have : CompleteSpace Ω := hΩ.completeSpace_coe
  refine no_evi_of_unbounded_below_on_balls fun μ => ?_
  refine ⟨Real.sqrt (((μ.toFiniteMeasure : Measure Ω) univ).toReal + 1),
    Real.sqrt_nonneg _, fun B => ?_⟩
  obtain ⟨c, hc, hEc⟩ := hliminf B
  obtain ⟨r, hr, hv⟩ := exists_bounded_borel_subset_of_volume hd hΩ.measurableSet hvol (inv_pos.2 hc)
  have hA_meas : MeasurableSet (Ω ∩ closedCube d r) :=
    hΩ.measurableSet.inter (measurableSet_closedCube d r)
  obtain ⟨hneg, heval⟩ :=
    subdomainRelaxedEnergy_uniformSubset hΩ.measurableSet hA_meas inter_subset_left hc hv hE
  refine ⟨uniformSubsetSubHK hΩ.measurableSet hA_meas inter_subset_left hc hv,
    hW r c hr hc hv,
    hk_dist_le_sqrt_mass_add_one μ (uniformSubsetSubSHK hΩ.measurableSet hA_meas inter_subset_left hc hv), ?_⟩
  rw [hφ r c hr hc hv hneg, heval, EReal.toReal_coe]
  exact hEc

/-- **Theorem 1.1(2) — Canonical Subdomain SHK No-Go on `SHKMeasure Ω` (`Ω` closed, infinite volume).** -/
theorem shk_subdomain_no_evi_canonical {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsClosed Ω) (hvol : volume Ω = ⊤)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ E c / c < B)
    {φ : SHKMeasure Ω → EReal} {W : Set (SHKMeasure Ω)}
    (hW : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
        (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      uniformSubsetSubSHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
        inter_subset_left hc hv ∈ W)
    (hφ : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
        (hv : volume (Ω ∩ closedCube d r) = ENNReal.ofReal c⁻¹)
        (hneg : energyNegative E volume
          (uniformSubsetSubHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
            inter_subset_left hc hv).extend ≠ ⊤),
      φ (uniformSubsetSubSHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
          inter_subset_left hc hv) =
        subdomainRelaxedEnergy volume hE hΩ.measurableSet
          (uniformSubsetSubHK hΩ.measurableSet (hΩ.measurableSet.inter (measurableSet_closedCube d r))
            inter_subset_left hc hv) hneg)
    (lam : ℝ) (u : ℝ → SHKMeasure Ω) :
    ¬ IsEVISolutionOn φ lam W u := by
  have : CompleteSpace Ω := hΩ.completeSpace_coe
  refine no_evi_of_unbounded_below_on_balls fun ν => ?_
  refine ⟨Real.pi / 2, by positivity, fun B => ?_⟩
  obtain ⟨c, hc, hEc⟩ := hliminf B
  obtain ⟨r, hr, hv⟩ := exists_bounded_borel_subset_of_volume hd hΩ.measurableSet hvol (inv_pos.2 hc)
  have hA_meas : MeasurableSet (Ω ∩ closedCube d r) :=
    hΩ.measurableSet.inter (measurableSet_closedCube d r)
  obtain ⟨hneg, heval⟩ :=
    subdomainRelaxedEnergy_uniformSubset hΩ.measurableSet hA_meas inter_subset_left hc hv hE
  refine ⟨uniformSubsetSubSHK hΩ.measurableSet hA_meas inter_subset_left hc hv,
    hW r c hr hc hv,
    shk_dist_le_pi_div_two ν (uniformSubsetSubSHK hΩ.measurableSet hA_meas inter_subset_left hc hv), ?_⟩
  rw [hφ r c hr hc hv hneg, heval, EReal.toReal_coe]
  exact hEc

/-! ## Part 2: Canonical Theorem 1.3 — Unconditional `HK` Mass Blow-Up and `SHK` Mass Escape -/

/-- Canonical relaxed internal energy `𝓔_{q, γ}` on `HKMeasure ℝ` for a finite Borel reference `γ`. -/
def weightedNegPowerEnergyHK {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (μ : HKMeasure ℝ) : EReal :=
  relaxedEnergy (Sec4.negPow q) (Sec3.isEnergyDensity_neg_rpow hq0 hq1.le) γ μ
    (energyNegative_ne_top_of_finite_reference (Sec3.isEnergyDensity_neg_rpow hq0 hq1.le) γ μ)

/-- Canonical relaxed internal energy `𝓔_{q, γ}` on `SHKMeasure ℝ` for a finite Borel reference `γ`. -/
def weightedNegPowerEnergySHK {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (ν : SHKMeasure ℝ) : EReal :=
  weightedNegPowerEnergyHK hq0 hq1 γ ν.toHKMeasure

theorem weightedNegPowerEnergyHK_neverBot {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] :
    NeverBot (weightedNegPowerEnergyHK hq0 hq1 γ) :=
  fun μ => relaxedEnergy_ne_bot _ _ γ μ _

theorem weightedNegPowerEnergySHK_neverBot {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] :
    NeverBot (weightedNegPowerEnergySHK hq0 hq1 γ) :=
  fun ν => weightedNegPowerEnergyHK_neverBot hq0 hq1 γ ν.toHKMeasure

theorem weightedNegPowerEnergyHK_lsc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] :
    LowerSemicontinuous (weightedNegPowerEnergyHK hq0 hq1 γ) := by
  have h := EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_narrow_finite γ
    (Sec3.isEnergyDensity_neg_rpow hq0 hq1.le)
  exact h.comp HKMeasure.continuous_toFiniteMeasure

theorem weightedNegPowerEnergySHK_lsc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] :
    LowerSemicontinuous (weightedNegPowerEnergySHK hq0 hq1 γ) :=
  (weightedNegPowerEnergyHK_lsc hq0 hq1 γ).comp SHKMeasure.lipschitzWith_toHKMeasure.continuous

/-- Exact representation `weightedNegPowerEnergyHK = -(energyNegative : EReal)`. -/
private lemma weightedNegPowerEnergyHK_eq_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (μ : HKMeasure ℝ) :
    weightedNegPowerEnergyHK hq0 hq1 γ μ =
      -((energyNegative (Sec4.negPow q) γ μ).toReal : EReal) := by
  unfold weightedNegPowerEnergyHK relaxedEnergy
  have hpos0 : energyPositive (Sec4.negPow q) γ μ = 0 := by
    unfold energyPositive
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
    have hnn := measureDensity_nonneg μ γ x
    simp only [Sec4.negPow, Pi.zero_apply]
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.2 (Real.rpow_nonneg hnn q))
  have hneg_ne : energyNegative (Sec4.negPow q) γ μ ≠ ⊤ :=
    energyNegative_ne_top_of_finite_reference (Sec3.isEnergyDensity_neg_rpow hq0 hq1.le) γ μ
  rw [hpos0, show slopeInf (Sec4.negPow q) = 0 from Sec3.slopeInf_neg_rpow hq0 hq1, zero_mul, add_zero, EReal.coe_ennreal_zero,
    zero_sub, ← EReal.coe_ennreal_toReal hneg_ne]

/-- Elementary Young inequality `a^q ≤ q t^(q-1) a + (1-q) t^q` for `a ≥ 0`, `t > 0`, `q ∈ (0, 1)`. -/
lemma young_rpow_le {q a t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 ≤ a) (ht : 0 < t) :
    a ^ q ≤ q * t ^ (q - 1) * a + (1 - q) * t ^ q := by
  have h1q : 0 < 1 - q := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted hq0.le h1q.le
    (show 0 ≤ a / t by positivity) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, Real.div_rpow ha ht.le] at hgm
  have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_pos_of_pos ht q).le
  have hlhs : a ^ q / t ^ q * t ^ q = a ^ q :=
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht q).ne'
  have hrhs : (q * (a / t) + (1 - q) * 1) * t ^ q = q * t ^ (q - 1) * a + (1 - q) * t ^ q := by
    have ht1 : t ^ q / t = t ^ (q - 1) := by
      conv_lhs => arg 2; rw [← Real.rpow_one t]
      rw [← Real.rpow_sub ht]
    calc (q * (a / t) + (1 - q) * 1) * t ^ q
        = q * (t ^ q / t) * a + (1 - q) * t ^ q := by ring
      _ = _ := by rw [ht1]
  linarith

/-- Direct Hölder inequality for `∫⁻_{s} (measureDensity μ γ)^q ∂γ ≤ (γ s)^(1-q) * (μ s)^q`
proved cleanly by integrating pointwise Young's inequality. -/
private lemma lintegral_rpow_density_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (μ : HKMeasure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ x in s, ENNReal.ofReal ((measureDensity μ γ x) ^ q) ∂γ).toReal ≤
      ((γ s).toReal) ^ (1 - q) * (((μ.toFiniteMeasure : Measure ℝ) s).toReal) ^ q := by
  have hG_ne : γ s ≠ ⊤ := measure_ne_top γ s
  have hM_ne : (μ.toFiniteMeasure : Measure ℝ) s ≠ ⊤ := measure_ne_top _ s
  set G : ℝ := (γ s).toReal
  set M : ℝ := ((μ.toFiniteMeasure : Measure ℝ) s).toReal
  have hG_nn : 0 ≤ G := ENNReal.toReal_nonneg
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hac_le : (∫⁻ x in s, ENNReal.ofReal (measureDensity μ γ x) ∂γ) ≤
      (μ.toFiniteMeasure : Measure ℝ) s := by
    have hdec := congrArg (fun m : Measure ℝ => m s) (measureDensity_decomposition μ γ)
    rw [Measure.add_apply, withDensity_apply _ hs] at hdec
    rw [hdec]
    exact le_add_left le_rfl
  have hI_ne : (∫⁻ x in s, ENNReal.ofReal ((measureDensity μ γ x) ^ q) ∂γ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (energyNegative_ne_top_of_finite_reference
      (Sec3.isEnergyDensity_neg_rpow hq0 hq1.le) γ μ) ?_
    unfold energyNegative
    calc (∫⁻ x in s, ENNReal.ofReal ((measureDensity μ γ x) ^ q) ∂γ)
        ≤ ∫⁻ x, ENNReal.ofReal ((measureDensity μ γ x) ^ q) ∂γ :=
          setLIntegral_le_lintegral s _
      _ = ∫⁻ x, ENNReal.ofReal (-Sec4.negPow q (measureDensity μ γ x)) ∂γ := by
          refine lintegral_congr fun x => ?_
          simp [Sec4.negPow]
  rcases hG_nn.eq_or_lt with hG0 | hG_pos
  · have hγ0 : γ s = 0 := (ENNReal.toReal_eq_zero_iff _).1 hG0.symm |>.resolve_right hG_ne
    have hres0 : γ.restrict s = 0 := Measure.restrict_eq_zero.2 hγ0
    rw [hres0, lintegral_zero_measure, ENNReal.toReal_zero]
    exact mul_nonneg (Real.rpow_nonneg hG_nn _) (Real.rpow_nonneg hM_nn _)
  · rcases hM_nn.eq_or_lt with hM0 | hM_pos
    · have hμ0 : (μ.toFiniteMeasure : Measure ℝ) s = 0 :=
        (ENNReal.toReal_eq_zero_iff _).1 hM0.symm |>.resolve_right hM_ne
      rw [hμ0, nonpos_iff_eq_zero] at hac_le
      have hdens0 : ∀ᵐ x ∂γ.restrict s, measureDensity μ γ x = 0 := by
        have h := (lintegral_eq_zero_iff (measureDensity_measurable μ γ).ennreal_ofReal).1 hac_le
        filter_upwards [h] with x hx
        exact le_antisymm (ENNReal.ofReal_eq_zero.1 hx) (measureDensity_nonneg μ γ x)
      have hzero : (∫⁻ x in s, ENNReal.ofReal ((measureDensity μ γ x) ^ q) ∂γ) = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hdens0] with x hx
        simp [hx, Real.zero_rpow hq0.ne']
      rw [hzero, ENNReal.toReal_zero]
      exact mul_nonneg (Real.rpow_nonneg hG_nn _) (Real.rpow_nonneg hM_nn _)
    · set t : ℝ := M / G
      have ht : 0 < t := div_pos hM_pos hG_pos
      have hm1 : Measurable (fun x => ENNReal.ofReal (q * t ^ (q - 1)) *
          ENNReal.ofReal (measureDensity μ γ x)) :=
        measurable_const.mul (measureDensity_measurable μ γ).ennreal_ofReal
      have hlin : (∫⁻ x in s, ENNReal.ofReal ((measureDensity μ γ x) ^ q) ∂γ) ≤
          ENNReal.ofReal (q * t ^ (q - 1)) * (μ.toFiniteMeasure : Measure ℝ) s +
            ENNReal.ofReal ((1 - q) * t ^ q) * γ s := by
        calc (∫⁻ x in s, ENNReal.ofReal ((measureDensity μ γ x) ^ q) ∂γ)
            ≤ ∫⁻ x in s, (ENNReal.ofReal (q * t ^ (q - 1)) *
                ENNReal.ofReal (measureDensity μ γ x) +
                ENNReal.ofReal ((1 - q) * t ^ q)) ∂γ := by
              refine lintegral_mono fun x => ?_
              have hnn := measureDensity_nonneg μ γ x
              have hqt : 0 ≤ q * t ^ (q - 1) := by positivity
              have h1qt : 0 ≤ (1 - q) * t ^ q := mul_nonneg (by linarith) (Real.rpow_nonneg ht.le q)
              rw [← ENNReal.ofReal_mul hqt, ← ENNReal.ofReal_add (mul_nonneg hqt hnn) h1qt]
              exact ENNReal.ofReal_le_ofReal (young_rpow_le hq0 hq1 hnn ht)
          _ = ENNReal.ofReal (q * t ^ (q - 1)) *
                (∫⁻ x in s, ENNReal.ofReal (measureDensity μ γ x) ∂γ) +
                ENNReal.ofReal ((1 - q) * t ^ q) * γ s := by
              rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_const, Measure.restrict_apply_univ]
          _ ≤ _ := by gcongr
      have hrhs_ne : ENNReal.ofReal (q * t ^ (q - 1)) * (μ.toFiniteMeasure : Measure ℝ) s +
          ENNReal.ofReal ((1 - q) * t ^ q) * γ s ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_ne,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_ne⟩
      have htr := ENNReal.toReal_mono hrhs_ne hlin
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_ne)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_ne),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (mul_nonneg (by linarith) (Real.rpow_nonneg ht.le q))] at htr
      have heq : q * t ^ (q - 1) * M + (1 - q) * t ^ q * G = G ^ (1 - q) * M ^ q := by
        simp only [t, Real.div_rpow hM_pos.le hG_pos.le]
        have h1 : M ^ (q - 1) * M = M ^ q := by
          conv_lhs => arg 2; rw [← Real.rpow_one M]
          rw [← Real.rpow_add hM_pos]; congr 1; ring
        have h2 : (G ^ (q - 1))⁻¹ = G ^ (1 - q) := by
          rw [← Real.rpow_neg hG_pos.le]; congr 1; ring
        have h3 : G / G ^ q = G ^ (1 - q) := by
          conv_lhs => arg 1; rw [← Real.rpow_one G]
          rw [← Real.rpow_sub hG_pos]
        calc q * (M ^ (q - 1) / G ^ (q - 1)) * M + (1 - q) * (M ^ q / G ^ q) * G
            = q * (M ^ (q - 1) * M) * (G ^ (q - 1))⁻¹ + (1 - q) * (G / G ^ q) * M ^ q := by ring
          _ = q * M ^ q * G ^ (1 - q) + (1 - q) * G ^ (1 - q) * M ^ q := by rw [h1, h2, h3]
          _ = G ^ (1 - q) * M ^ q := by ring
      linarith

/-- Global Hölder lower bound on canonical `weightedNegPowerEnergyHK`. -/
theorem weightedNegPowerEnergyHK_holder_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (μ : HKMeasure ℝ) :
    -(weightedNegPowerEnergyHK hq0 hq1 γ μ).toReal ≤
      ((γ univ).toReal) ^ (1 - q) * (((μ.toFiniteMeasure : Measure ℝ) univ).toReal) ^ q := by
  rw [weightedNegPowerEnergyHK_eq_neg, ← EReal.coe_neg, EReal.toReal_coe, neg_neg]
  have heq : energyNegative (Sec4.negPow q) γ μ =
      ∫⁻ x in univ, ENNReal.ofReal ((measureDensity μ γ x) ^ q) ∂γ := by
    rw [Measure.restrict_univ]
    unfold energyNegative
    refine lintegral_congr fun x => ?_
    simp [Sec4.negPow]
  rw [heq]
  exact lintegral_rpow_density_le hq0 hq1 γ μ MeasurableSet.univ

/-- Split Hölder lower bound on `[-R, R]` and `[-R, R]ᶜ` for canonical `weightedNegPowerEnergySHK`. -/
theorem weightedNegPowerEnergySHK_split_holder_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (hγ_le : γ ≤ volume)
    (ν : SHKMeasure ℝ) {R : ℝ} (hR : 0 < R) :
    let G := (γ univ).toReal;
    let p := ((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)).toReal;
    -(weightedNegPowerEnergySHK hq0 hq1 γ ν).toReal ≤
      (2 * R) ^ (1 - q) * p ^ q + G ^ (1 - q) * (1 - p) ^ q := by
  intro G p
  unfold weightedNegPowerEnergySHK
  rw [weightedNegPowerEnergyHK_eq_neg, ← EReal.coe_neg, EReal.toReal_coe, neg_neg]
  have hmeas : MeasurableSet (Icc (-R) R) := measurableSet_Icc
  have hsplit : energyNegative (Sec4.negPow q) γ ν.toHKMeasure =
      (∫⁻ x in Icc (-R) R, ENNReal.ofReal ((measureDensity ν.toHKMeasure γ x) ^ q) ∂γ) +
        (∫⁻ x in (Icc (-R) R)ᶜ, ENNReal.ofReal ((measureDensity ν.toHKMeasure γ x) ^ q) ∂γ) := by
    rw [lintegral_add_compl _ hmeas]
    unfold energyNegative
    refine lintegral_congr fun x => ?_
    simp [Sec4.negPow]
  have hneg_ne : energyNegative (Sec4.negPow q) γ ν.toHKMeasure ≠ ⊤ :=
    energyNegative_ne_top_of_finite_reference (Sec3.isEnergyDensity_neg_rpow hq0 hq1.le) γ ν.toHKMeasure
  have h1_ne : (∫⁻ x in Icc (-R) R, ENNReal.ofReal ((measureDensity ν.toHKMeasure γ x) ^ q) ∂γ) ≠ ⊤ :=
    ne_top_of_le_ne_top hneg_ne (by rw [hsplit]; exact le_self_add)
  have h2_ne : (∫⁻ x in (Icc (-R) R)ᶜ, ENNReal.ofReal ((measureDensity ν.toHKMeasure γ x) ^ q) ∂γ) ≠ ⊤ :=
    ne_top_of_le_ne_top hneg_ne (by rw [hsplit]; exact le_add_self)
  rw [hsplit, ENNReal.toReal_add h1_ne h2_ne]
  have hb1 := lintegral_rpow_density_le hq0 hq1 γ ν.toHKMeasure hmeas
  have hb2 := lintegral_rpow_density_le hq0 hq1 γ ν.toHKMeasure hmeas.compl
  have hγ_ball : (γ (Icc (-R) R)).toReal ≤ 2 * R := by
    have hle : γ (Icc (-R) R) ≤ ENNReal.ofReal (2 * R) := by
      calc γ (Icc (-R) R) ≤ volume (Icc (-R) R) := hγ_le (Icc (-R) R)
        _ = ENNReal.ofReal (2 * R) := by rw [Real.volume_Icc]; congr 1; ring
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by linarith)] at htr
  have hγ_compl : (γ (Icc (-R) R)ᶜ).toReal ≤ G :=
    ENNReal.toReal_mono (measure_ne_top γ univ) (measure_mono (subset_univ _))
  have hcompl_mass : (((ν.toHKMeasure.toFiniteMeasure : Measure ℝ) (Icc (-R) R)ᶜ)).toReal = 1 - p := by
    change ((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal = 1 - p
    rw [prob_compl_eq_one_sub hmeas, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hball_mass : (((ν.toHKMeasure.toFiniteMeasure : Measure ℝ) (Icc (-R) R))).toReal = p := rfl
  rw [hball_mass] at hb1
  rw [hcompl_mass] at hb2
  have hp1 : p ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := (ν.toProbabilityMeasure : Measure ℝ)) (s := Icc (-R) R))
  have h1q : 0 ≤ 1 - q := by linarith
  have hstep1 : ((γ (Icc (-R) R)).toReal) ^ (1 - q) * p ^ q ≤ (2 * R) ^ (1 - q) * p ^ q := by
    have : 0 ≤ p ^ q := Real.rpow_nonneg ENNReal.toReal_nonneg q
    gcongr
  have hstep2 : ((γ (Icc (-R) R)ᶜ).toReal) ^ (1 - q) * (1 - p) ^ q ≤ G ^ (1 - q) * (1 - p) ^ q := by
    have : 0 ≤ (1 - p) ^ q := Real.rpow_nonneg (sub_nonneg.2 hp1) q
    gcongr
  linarith

/-- Exact energy evaluation on `c • γ` for canonical `weightedNegPowerEnergyHK`. -/
theorem weightedNegPowerEnergyHK_const_scale {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] {c : ℝ} (hc : 0 < c) :
    let w : HKMeasure ℝ := ⟨⟨ENNReal.ofReal c • γ,
      ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top γ univ)]⟩⟩⟩
    weightedNegPowerEnergyHK hq0 hq1 γ w =
      ((-(c ^ q * (γ univ).toReal) : ℝ) : EReal) := by
  intro w
  rw [weightedNegPowerEnergyHK_eq_neg]
  have hwd : (w.toFiniteMeasure : Measure ℝ) = γ.withDensity (fun _ => ENNReal.ofReal c) := by
    ext s hs
    rw [withDensity_apply _ hs, lintegral_const, Measure.restrict_apply_univ]
    rfl
  have hdens_ae : measureDensity w γ =ᵐ[γ] fun _ => c := by
    have hrn := Measure.rnDeriv_withDensity γ (measurable_const : Measurable fun _ : ℝ => ENNReal.ofReal c)
    rw [← hwd] at hrn
    filter_upwards [hrn] with x hx
    simp [measureDensity, hx, ENNReal.toReal_ofReal hc.le]
  have hneg_eq : energyNegative (Sec4.negPow q) γ w = ENNReal.ofReal (c ^ q) * γ univ := by
    unfold energyNegative
    have hcongr : (fun x => ENNReal.ofReal (-Sec4.negPow q (measureDensity w γ x))) =ᵐ[γ]
        fun _ => ENNReal.ofReal (c ^ q) := by
      filter_upwards [hdens_ae] with x hx
      simp [hx, Sec4.negPow]
    rw [lintegral_congr_ae hcongr, lintegral_const]
  rw [hneg_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le q), ← EReal.coe_neg]

/-- Normalized probability reference measure `γ / γ(ℝ)` as an actual `SHKMeasure ℝ`. -/
def normalizedRefSHK (γ : Measure ℝ) [IsFiniteMeasure γ] (hG : 0 < (γ univ).toReal) :
    SHKMeasure ℝ :=
  have hne0 : γ univ ≠ 0 := fun h => by simp [h] at hG
  have hprob : IsProbabilityMeasure ((γ univ)⁻¹ • γ) := by
    refine ⟨?_⟩
    simp [ENNReal.inv_mul_cancel hne0 (measure_ne_top γ univ)]
  ⟨⟨(γ univ)⁻¹ • γ, hprob⟩⟩

/-- Exact energy evaluation on `bar_γ = γ / G` for canonical `weightedNegPowerEnergySHK`. -/
theorem weightedNegPowerEnergySHK_normalizedRef {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (hG : 0 < (γ univ).toReal) :
    weightedNegPowerEnergySHK hq0 hq1 γ (normalizedRefSHK γ hG) =
      ((-((γ univ).toReal ^ (1 - q)) : ℝ) : EReal) := by
  set G : ℝ := (γ univ).toReal
  have heq_w : (normalizedRefSHK γ hG).toHKMeasure =
      ⟨⟨ENNReal.ofReal G⁻¹ • γ,
        ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top γ univ)]⟩⟩⟩ := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change (γ univ)⁻¹ • γ = ENNReal.ofReal G⁻¹ • γ
    congr 1
    rw [ENNReal.ofReal_inv_of_pos hG, ENNReal.ofReal_toReal (measure_ne_top γ univ)]
  unfold weightedNegPowerEnergySHK
  rw [heq_w, weightedNegPowerEnergyHK_const_scale hq0 hq1 γ (inv_pos.2 hG)]
  congr 2
  rw [Real.inv_rpow hG.le, ← div_eq_inv_mul]
  conv_lhs => arg 1; rw [← Real.rpow_one (γ univ).toReal]
  rw [← Real.rpow_sub hG]

/-- **Theorem 1.3(1) — Unconditional Canonical HK Mass Blow-Up on `HKMeasure ℝ`.**
For ANY finite Borel reference `γ` on `ℝ` with `G = γ(ℝ) > 0`, ANY `q ∈ (0, 1)`, ANY `EVI_0`
solution `u : ℝ → HKMeasure ℝ` of canonical `weightedNegPowerEnergyHK hq0 hq1 γ` starting at `μ₀`,
and ANY `t > 0`, equation (1.2) holds outright! -/
theorem hk_m_eps_mass_blowup_canonical {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (hG : 0 < (γ univ).toReal)
    {u : ℝ → HKMeasure ℝ} {μ₀ : HKMeasure ℝ}
    (hu : IsEVISolution (weightedNegPowerEnergyHK hq0 hq1 γ) 0 u)
    (hstart : StartsAt u μ₀) {t : ℝ} (ht : 0 < t) :
    let G := (γ univ).toReal
    let M0 := ((μ₀.toFiniteMeasure : Measure ℝ) univ).toReal
    let Mt := (((u t).toFiniteMeasure : Measure ℝ) univ).toReal
    (1 - q) * (2 * q) ^ (q / (1 - q)) * t ^ (q / (1 - q)) * G ^ q -
        M0 / (2 * t * G ^ (1 - q)) ≤ Mt ^ q := by
  intro G M0 Mt
  have h1q : 0 < 1 - q := by linarith
  set c : ℝ := (2 * q * t) ^ (1 / (1 - q))
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let w : HKMeasure ℝ := ⟨⟨ENNReal.ofReal c • γ,
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top γ univ)]⟩⟩⟩
  have hw_eval : weightedNegPowerEnergyHK hq0 hq1 γ w = ((-(c ^ q * G) : ℝ) : EReal) :=
    weightedNegPowerEnergyHK_const_scale hq0 hq1 γ hc
  have hw_dom : w ∈ dom (weightedNegPowerEnergyHK hq0 hq1 γ) := by
    change weightedNegPowerEnergyHK hq0 hq1 γ w < ⊤
    rw [hw_eval]; exact EReal.coe_lt_top _
  have hreg := hu.energy_le_of_startsAt (weightedNegPowerEnergyHK_neverBot hq0 hq1 γ)
    (weightedNegPowerEnergyHK_lsc hq0 hq1 γ) hstart hw_dom ht
  have hexp0 : expWeight 0 t = t := by simp [expWeight]
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, hexp0] at hreg
  rw [hw_eval, EReal.toReal_coe] at hreg
  have hdist : dist μ₀ w ^ 2 ≤ M0 + c * G := by
    have h1 := HKMeasure.hkSpace.dist_sq_le_mass_add μ₀ w
    have hmw : HKMeasure.hkSpace.mass w = c * G := by
      change ((ENNReal.ofReal c • γ) univ).toReal = c * G
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
    change dist μ₀ w ^ 2 ≤ HKMeasure.hkSpace.mass μ₀ + HKMeasure.hkSpace.mass w at h1
    rw [hmw] at h1
    exact h1
  have hhold := weightedNegPowerEnergyHK_holder_bound hq0 hq1 γ (u t)
  have hcomb : (c ^ q - c / (2 * t)) * G - M0 / (2 * t) ≤ G ^ (1 - q) * Mt ^ q := by
    have hdiv : dist μ₀ w ^ 2 / (2 * t) ≤ (M0 + c * G) / (2 * t) :=
      div_le_div_of_nonneg_right hdist (by positivity)
    have hrhs : -(c ^ q * G) + (M0 + c * G) / (2 * t) = -((c ^ q - c / (2 * t)) * G - M0 / (2 * t)) := by
      field_simp [ht.ne']; ring
    linarith
  have hc_opt : c ^ q - c / (2 * t) = (1 - q) * (2 * q) ^ (q / (1 - q)) * t ^ (q / (1 - q)) := by
    have hcq : c ^ q = (2 * q * t) ^ (q / (1 - q)) := by
      simp only [c, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * q * t)]
      congr 1; field_simp [h1q.ne']
    have hc1 : c / (2 * t) = q * (2 * q * t) ^ (q / (1 - q)) := by
      have hpow : (2 * q * t) ^ (1 / (1 - q)) = (2 * q * t) * (2 * q * t) ^ (q / (1 - q)) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (2 * q * t)]
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * q * t)]
        congr 1; field_simp [h1q.ne']; ring
      simp only [c, hpow]
      field_simp [ht.ne']
    rw [hcq, hc1, Real.mul_rpow (by positivity) ht.le]
    ring
  rw [hc_opt] at hcomb
  have hGpow : 0 < G ^ (1 - q) := Real.rpow_pos_of_pos hG _
  have hdiv := div_le_div_of_nonneg_right hcomb hGpow.le
  rw [mul_div_cancel_left₀ _ hGpow.ne', sub_div, mul_div_assoc] at hdiv
  have hGdiv : G / G ^ (1 - q) = G ^ q := by
    conv_lhs => arg 1; rw [← Real.rpow_one G]
    rw [← Real.rpow_sub hG]; congr 1; ring
  rw [hGdiv, div_div] at hdiv
  exact hdiv

/-- **Theorem 1.3(1) at `q = 1/2`:** `Mt ≥ (1/4) t² G - (1/2) M0` outright on `HKMeasure ℝ`. -/
theorem hk_m_eps_mass_blowup_half_canonical
    (γ : Measure ℝ) [IsFiniteMeasure γ] (hG : 0 < (γ univ).toReal)
    {u : ℝ → HKMeasure ℝ} {μ₀ : HKMeasure ℝ}
    (hu : IsEVISolution (weightedNegPowerEnergyHK (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) γ) 0 u)
    (hstart : StartsAt u μ₀) {t : ℝ} (ht : 0 < t) :
    let G := (γ univ).toReal
    let M0 := ((μ₀.toFiniteMeasure : Measure ℝ) univ).toReal
    let Mt := (((u t).toFiniteMeasure : Measure ℝ) univ).toReal
    1 / 4 * t ^ 2 * G - 1 / 2 * M0 ≤ Mt := by
  intro G M0 Mt
  have h := hk_m_eps_mass_blowup_canonical (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) γ hG hu hstart ht
  dsimp only at h
  have hhalf_exp : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have h1m : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf_exp, h1m, Real.rpow_one, Real.rpow_one] at h
  have hsqG : (γ univ).toReal ^ (1 / 2 : ℝ) = Real.sqrt G := Real.sqrt_eq_rpow G |>.symm
  have hsqM : (((u t).toFiniteMeasure : Measure ℝ) univ).toReal ^ (1 / 2 : ℝ) = Real.sqrt Mt :=
    Real.sqrt_eq_rpow Mt |>.symm
  rw [hsqG, hsqM] at h
  have hMt_nn : 0 ≤ Mt := ENNReal.toReal_nonneg
  by_cases hrhs : 0 ≤ 1 / 2 * t * Real.sqrt G - M0 / (2 * t * Real.sqrt G)
  · have hsq := pow_le_pow_left₀ hrhs (by linarith : 1 / 2 * t * Real.sqrt G - M0 / (2 * t * Real.sqrt G) ≤ Real.sqrt Mt) 2
    rw [Real.sq_sqrt hMt_nn] at hsq
    have hexp : (1 / 2 * t * Real.sqrt G - M0 / (2 * t * Real.sqrt G)) ^ 2 =
        1 / 4 * t ^ 2 * G - 1 / 2 * M0 + (M0 / (2 * t * Real.sqrt G)) ^ 2 := by
      have hsqrtG_ne : Real.sqrt G ≠ 0 := (Real.sqrt_pos.2 hG).ne'
      have hsq_g : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG.le
      field_simp [ht.ne', hsqrtG_ne]
      rw [hsq_g]; ring
    have hnn : 0 ≤ (M0 / (2 * t * Real.sqrt G)) ^ 2 := sq_nonneg _
    linarith
  · push Not at hrhs
    have hM0_nn : 0 ≤ M0 := ENNReal.toReal_nonneg
    have hmul := mul_lt_mul_of_pos_right hrhs (show 0 < 2 * t * Real.sqrt G by positivity)
    rw [zero_mul, sub_mul, div_mul_cancel₀ _ (show 2 * t * Real.sqrt G ≠ 0 by positivity)] at hmul
    have hsq_g : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt hG.le
    have : 1 / 2 * t * Real.sqrt G * (2 * t * Real.sqrt G) = t ^ 2 * G := by
      calc 1 / 2 * t * Real.sqrt G * (2 * t * Real.sqrt G)
          = t ^ 2 * (Real.sqrt G * Real.sqrt G) := by ring
        _ = t ^ 2 * G := by rw [hsq_g]
    linarith

/-- **Theorem 1.3(2) — Unconditional Canonical SHK Mass Escape on `SHKMeasure ℝ`.**
For ANY finite Borel reference `γ ≤ volume` on `ℝ` with `G = γ(ℝ) > 0`, ANY `q ∈ (0, 1)`, ANY `EVI_0`
solution `v : ℝ → SHKMeasure ℝ` of canonical `weightedNegPowerEnergySHK hq0 hq1 γ` starting at `ν₀`,
ANY `t > 0`, and ANY `R > 0`, equation (1.3) holds outright! -/
theorem shk_m_eps_mass_escape_canonical {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (hG : 0 < (γ univ).toReal) (hγ_le : γ ≤ volume)
    {v : ℝ → SHKMeasure ℝ} {ν₀ : SHKMeasure ℝ}
    (hv : IsEVISolution (weightedNegPowerEnergySHK hq0 hq1 γ) 0 v)
    (hstart : StartsAt v ν₀) {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    let G := (γ univ).toReal
    (((v t).toProbabilityMeasure : Measure ℝ) (Icc (-R) R)).toReal ≤
      ((2 * R) ^ (1 - q) + Real.pi ^ 2 / (8 * t)) / (q * G ^ (1 - q)) := by
  intro G
  let barγ := normalizedRefSHK γ hG
  have hbar_eval : weightedNegPowerEnergySHK hq0 hq1 γ barγ = ((-(G ^ (1 - q)) : ℝ) : EReal) :=
    weightedNegPowerEnergySHK_normalizedRef hq0 hq1 γ hG
  have hbar_dom : barγ ∈ dom (weightedNegPowerEnergySHK hq0 hq1 γ) := by
    change weightedNegPowerEnergySHK hq0 hq1 γ barγ < ⊤
    rw [hbar_eval]; exact EReal.coe_lt_top _
  have hreg := hv.energy_le_of_startsAt (weightedNegPowerEnergySHK_neverBot hq0 hq1 γ)
    (weightedNegPowerEnergySHK_lsc hq0 hq1 γ) hstart hbar_dom ht
  have hexp0 : expWeight 0 t = t := by simp [expWeight]
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, hexp0] at hreg
  rw [hbar_eval, EReal.toReal_coe] at hreg
  have hdist : dist ν₀ barγ ≤ Real.pi / 2 := shk_dist_le_pi_div_two ν₀ barγ
  have hdist_sq : dist ν₀ barγ ^ 2 / (2 * t) ≤ Real.pi ^ 2 / (8 * t) := by
    have hsq : dist ν₀ barγ ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ dist_nonneg hdist 2
    have hdiv := div_le_div_of_nonneg_right hsq (show 0 ≤ 2 * t by positivity)
    have heq : (Real.pi / 2) ^ 2 / (2 * t) = Real.pi ^ 2 / (8 * t) := by field_simp [ht.ne']; ring
    linarith
  have hhold := weightedNegPowerEnergySHK_split_holder_bound hq0 hq1 γ hγ_le (v t) hR
  dsimp only at hhold
  set p : ℝ := (((v t).toProbabilityMeasure : Measure ℝ) (Icc (-R) R)).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (v t).toProbabilityMeasure) (s := Icc (-R) R))
    simpa using this
  have hpq : p ^ q ≤ 1 := by
    simpa [Real.one_rpow] using Real.rpow_le_rpow hp0 hp1 hq0.le
  have h1pq : (1 - p) ^ q ≤ 1 - q * p := by
    have := young_rpow_le hq0 hq1 (show 0 ≤ 1 - p by linarith) one_pos
    simp only [Real.one_rpow, mul_one] at this
    linarith
  have hstep1 : (2 * R) ^ (1 - q) * p ^ q ≤ (2 * R) ^ (1 - q) :=
    mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hpq
  have hstep2 : G ^ (1 - q) * (1 - p) ^ q ≤ G ^ (1 - q) * (1 - q * p) :=
    mul_le_mul_of_nonneg_left h1pq (Real.rpow_nonneg hG.le _)
  have hkey : q * G ^ (1 - q) * p ≤ (2 * R) ^ (1 - q) + Real.pi ^ 2 / (8 * t) := by
    have : G ^ (1 - q) * (1 - q * p) = G ^ (1 - q) - q * G ^ (1 - q) * p := by ring
    linarith
  exact (le_div_iff₀ (mul_pos hq0 (Real.rpow_pos_of_pos hG _))).2 (by linarith)

/-! ### Explicit Exponential Weight Family `m_ε(x) = exp(-ε √(1 + x²))` and `ε ↓ 0` Limits -/

/-- Explicit exponential weight measure `γ_ε = exp(-ε √(1 + x²)) Leb` on `ℝ`. -/
def expWeightMeasure (ε : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (-ε * Real.sqrt (1 + x ^ 2))))

theorem expWeightMeasure_le_volume {ε : ℝ} (hε : 0 < ε) :
    expWeightMeasure ε ≤ volume := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [expWeightMeasure, withDensity_apply _ hs]
  calc (∫⁻ x in s, ENNReal.ofReal (Real.exp (-ε * Real.sqrt (1 + x ^ 2))) ∂volume)
      ≤ ∫⁻ _x in s, (1 : ℝ≥0∞) ∂volume := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)))
    _ = volume s := by simp

/-- Exact two-sided mass bounds `2 e^(-ε) / ε ≤ γ_ε(ℝ) ≤ 2 / ε` (proving `IsFiniteMeasure`
and `G_ε → +∞` as `ε ↓ 0`). -/
theorem expWeightMeasure_univ_bounds {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (2 * Real.exp (-ε) / ε) ≤ expWeightMeasure ε univ ∧
    expWeightMeasure ε univ ≤ ENNReal.ofReal (2 / ε) := by
  have hint_pos : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ε * x)) ∂volume =
      ENNReal.ofReal (1 / ε) := by
    have hint_real : ∫ x in Ioi (0 : ℝ), Real.exp (-ε * x) = 1 / ε := by
      have h := integral_exp_neg_mul_rpow zero_lt_one hε
      simpa [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Real.rpow_neg_one, one_div] using h
    have hi : IntegrableOn (fun x : ℝ => Real.exp (-ε * x)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => (Real.exp_pos _).le), hint_real]
  have hint_abs : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-ε * |x|)) ∂volume =
      ENNReal.ofReal (2 / ε) := by
    have hsplit := lintegral_add_compl (μ := volume)
      (fun x : ℝ => ENNReal.ofReal (Real.exp (-ε * |x|))) (measurableSet_Ioi (a := (0 : ℝ)))
    rw [← hsplit]
    have hR : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ε * |x|)) ∂volume =
        ENNReal.ofReal (1 / ε) := by
      rw [← hint_pos]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_pos hx]
    have hL : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (Real.exp (-ε * |x|)) ∂volume =
        ENNReal.ofReal (1 / ε) := by
      have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := by ext x; simp
      rw [hcompl]
      have hIio : ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (-ε * |x|)) ∂volume =
          ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-ε * |x|)) ∂volume :=
        setLIntegral_congr Iio_ae_eq_Iic.symm
      rw [hIio]
      have hneg_map : ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-ε * |x|)) ∂volume =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ε * |x|)) ∂volume := by
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
        have hcomp := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun x : ℝ => ENNReal.ofReal (Real.exp (-ε * |x|))) (Ioi (0 : ℝ))
        rw [hpre] at hcomp
        simpa [abs_neg] using hcomp
      rw [hneg_map, hR]
    rw [hR, hL, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [expWeightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  constructor
  · have hmul : ENNReal.ofReal (2 * Real.exp (-ε) / ε) =
        ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal (2 / ε) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
    rw [hmul, ← hint_abs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hsq : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h1 : (1 + |x|) ^ 2 = 1 + 2 * |x| + x ^ 2 := by rw [add_sq, sq_abs]; ring
      linarith [abs_nonneg x]
    nlinarith
  · rw [← hint_abs]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hsq : |x| ≤ Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith

theorem expWeightMeasure_isFinite {ε : ℝ} (hε : 0 < ε) :
    IsFiniteMeasure (expWeightMeasure ε) :=
  ⟨lt_of_le_of_lt (expWeightMeasure_univ_bounds hε).2 ENNReal.ofReal_lt_top⟩

theorem expWeightMeasure_toReal_bounds {ε : ℝ} (hε : 0 < ε) :
    2 * Real.exp (-ε) / ε ≤ (expWeightMeasure ε univ).toReal ∧
    (expWeightMeasure ε univ).toReal ≤ 2 / ε := by
  have := expWeightMeasure_isFinite hε
  obtain ⟨hlo, hhi⟩ := expWeightMeasure_univ_bounds hε
  constructor
  · have h := ENNReal.toReal_mono (measure_ne_top _ _) hlo
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Total mass of the exponential reference tends to infinity as ε decreases to zero. -/
theorem expWeightMeasure_mass_tendsto_atTop :
    Tendsto (fun ε : ℝ ↦ ((expWeightMeasure ε) univ).toReal) (𝓝[>] 0) atTop := by
  have hinv := Tendsto.const_mul_atTop (show 0 < 2 * Real.exp (-1) by positivity) tendsto_inv_nhdsGT_zero
  apply tendsto_atTop_mono' _ _ hinv
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  rw [← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hε.2] : -1 ≤ -ε)) zero_le_two)
    hε.1.le).trans (expWeightMeasure_toReal_bounds hε.1).1

/-- E6 Theorem 1.3(1) for the exponential references, every 0 < q < 1 and t > 0,
given an EVI₀ flow for each positive ε. The bound for a general finite reference is
`hk_m_eps_mass_blowup_canonical`. Proof of passage to the limit by codex. -/
theorem hk_expWeight_mass_tendsto_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μ₀ : HKMeasure ℝ} {t : ℝ} (ht : 0 < t)
    (u : ∀ ε : ℝ, 0 < ε → ℝ → HKMeasure ℝ)
    (hu : ∀ (ε : ℝ) (hε : 0 < ε),
      haveI := expWeightMeasure_isFinite hε
      IsEVISolution (weightedNegPowerEnergyHK hq0 hq1 (expWeightMeasure ε)) 0 (u ε hε) ∧
      StartsAt (u ε hε) μ₀) :
    Tendsto (fun ε : ℝ ↦
      if hε : 0 < ε then (((u ε hε t).toFiniteMeasure : Measure ℝ) univ).toReal else 0)
      (𝓝[>] 0) atTop := by
  let G := fun ε : ℝ ↦ ((expWeightMeasure ε) univ).toReal
  let M₀ := ((μ₀.toFiniteMeasure : Measure ℝ) univ).toReal
  let K := (1 - q) * (2 * q) ^ (q / (1 - q)) * t ^ (q / (1 - q))
  have hK : 0 < K := mul_pos (mul_pos (sub_pos.mpr hq1) (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos ht _)
  have hG : Tendsto G (𝓝[>] 0) atTop := expWeightMeasure_mass_tendsto_atTop
  have hlower : Tendsto (fun ε ↦ K * G ε ^ q + -(M₀ / (2 * t))) (𝓝[>] 0) atTop :=
    (Tendsto.const_mul_atTop hK ((tendsto_rpow_atTop hq0).comp hG)).atTop_add tendsto_const_nhds
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [self_mem_nhdsWithin, hG.eventually_ge_atTop 1,
    hlower.eventually_ge_atTop ((max 0 b) ^ q)] with ε hε hg hb
  have hε0 : 0 < ε := hε
  have := expWeightMeasure_isFinite hε0
  have hpos : 0 < G ε := zero_lt_one.trans_le hg
  have hbound := hk_m_eps_mass_blowup_canonical hq0 hq1 (expWeightMeasure ε) hpos
    (hu ε hε0).1 (hu ε hε0).2 ht
  let M := (((u ε hε0 t).toFiniteMeasure : Measure ℝ) univ).toReal
  change K * G ε ^ q - M₀ / (2 * t * G ε ^ (1 - q)) ≤ M ^ q at hbound
  have hden : 2 * t ≤ 2 * t * G ε ^ (1 - q) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hg (sub_nonneg.mpr hq1.le))
  have herr := div_le_div_of_nonneg_left (show 0 ≤ M₀ from ENNReal.toReal_nonneg) (by positivity) hden
  have hpow : (max 0 b) ^ q ≤ M ^ q := by linarith
  simp only [hε0, ↓reduceDIte]
  exact (le_max_right 0 b).trans ((Real.rpow_le_rpow_iff (le_max_left 0 b) ENNReal.toReal_nonneg hq0).1 hpow)

/-- **Theorem 1.3(1) — Actual `ε ↓ 0` HK mass divergence for `m_ε = exp(-ε √(1 + x²))` at `q = 1/2`.** -/
theorem hk_expWeight_mass_tendsto_atTop_half {μ₀ : HKMeasure ℝ} {t : ℝ} (ht : 0 < t)
    (u : ∀ ε : ℝ, 0 < ε → ℝ → HKMeasure ℝ)
    (hu : ∀ (ε : ℝ) (hε : 0 < ε),
      haveI := expWeightMeasure_isFinite hε
      IsEVISolution (weightedNegPowerEnergyHK (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (expWeightMeasure ε)) 0 (u ε hε) ∧
      StartsAt (u ε hε) μ₀) :
    Tendsto (fun ε : ℝ =>
        if hε : 0 < ε then (((u ε hε t).toFiniteMeasure : Measure ℝ) univ).toReal else 0)
      (𝓝[>] 0) atTop :=
  hk_expWeight_mass_tendsto_atTop (by norm_num) (by norm_num) ht u hu

/-- **Theorem 1.3(2) — Actual `ε ↓ 0` SHK mass escape (`ν^ε(t)([-R, R]) → 0`) for `m_ε = exp(-ε √(1 + x²))`.** -/
theorem shk_expWeight_ball_mass_tendsto_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {ν₀ : SHKMeasure ℝ} {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (v : ∀ ε : ℝ, 0 < ε → ℝ → SHKMeasure ℝ)
    (hv : ∀ (ε : ℝ) (hε : 0 < ε),
      haveI := expWeightMeasure_isFinite hε
      IsEVISolution (weightedNegPowerEnergySHK hq0 hq1 (expWeightMeasure ε)) 0 (v ε hε) ∧
      StartsAt (v ε hε) ν₀) :
    Tendsto (fun ε : ℝ =>
        if hε : 0 < ε then
          (((v ε hε t).toProbabilityMeasure : Measure ℝ) (Icc (-R) R)).toReal
        else 0)
      (𝓝[>] 0) (𝓝 0) := by
  have h1q : 0 < 1 - q := by linarith
  set C : ℝ := ((2 * R) ^ (1 - q) + Real.pi ^ 2 / (8 * t)) / (q * (2 * Real.exp (-1)) ^ (1 - q))
  have hupper : Tendsto (fun ε : ℝ => C * ε ^ (1 - q)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => C * ε ^ (1 - q)) :=
      continuous_const.mul (Real.continuous_rpow_const h1q.le)
    simpa [Real.zero_rpow h1q.ne'] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    simp only [hε', ↓reduceDIte]
    exact ENNReal.toReal_nonneg
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    have hε0 : 0 < ε := hε.1
    simp only [hε0, ↓reduceDIte]
    have := expWeightMeasure_isFinite hε0
    have hG_lo := (expWeightMeasure_toReal_bounds hε0).1
    have hG_pos : 0 < (expWeightMeasure ε univ).toReal := lt_of_lt_of_le (by positivity) hG_lo
    have hesc := shk_m_eps_mass_escape_canonical hq0 hq1 (expWeightMeasure ε) hG_pos
      (expWeightMeasure_le_volume hε0) (hv ε hε0).1 (hv ε hε0).2 ht hR
    have hexp : Real.exp (-1) ≤ Real.exp (-ε) := Real.exp_le_exp.2 (by linarith [hε.2])
    have hG_ge : 2 * Real.exp (-1) / ε ≤ (expWeightMeasure ε univ).toReal :=
      (div_le_div_of_nonneg_right (by linarith) hε0.le).trans hG_lo
    have hpow_ge : (2 * Real.exp (-1) / ε) ^ (1 - q) ≤ ((expWeightMeasure ε univ).toReal) ^ (1 - q) :=
      Real.rpow_le_rpow (by positivity) hG_ge h1q.le
    have hden_ge : q * (2 * Real.exp (-1) / ε) ^ (1 - q) ≤
        q * ((expWeightMeasure ε univ).toReal) ^ (1 - q) :=
      mul_le_mul_of_nonneg_left hpow_ge hq0.le
    have hstep := div_le_div_of_nonneg_left
      (show 0 ≤ (2 * R) ^ (1 - q) + Real.pi ^ 2 / (8 * t) by positivity)
      (mul_pos hq0 (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.exp (-1) / ε) _))
      hden_ge
    have hrew : ((2 * R) ^ (1 - q) + Real.pi ^ 2 / (8 * t)) /
        (q * (2 * Real.exp (-1) / ε) ^ (1 - q)) = C * ε ^ (1 - q) := by
      dsimp only [C]
      rw [Real.div_rpow (by positivity) hε0.le]
      field_simp [hq0.ne', (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-1)) _).ne',
        (Real.rpow_pos_of_pos hε0 _).ne']
    linarith

end EVIPaper.Sec6.InfiniteVolume
