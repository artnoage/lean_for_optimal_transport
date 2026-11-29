module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicStatic
public import EVIPaper.Found.G.RadialArctanRegularity
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! codex. Spatial regularity of the target and the radius in LMS23 (4.43)–(4.44). -/

@[expose] public section

namespace EVIPaper

open Set Filter
open scoped Topology NNReal

private theorem abs_charFactor_sub (τ a b : ℝ) :
    |hopfLaxCharFactor τ a - hopfLaxCharFactor τ b| = 2 * |τ| * |a - b| := by
  rw [show hopfLaxCharFactor τ a - hopfLaxCharFactor τ b = 2 * τ * (a - b) by
    unfold hopfLaxCharFactor; ring, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem abs_charQuotient_sub {τ A B d : ℝ} (hd : 0 < d) (hA : d ≤ A) (hB : d ≤ B) :
    |τ / A - τ / B| ≤ |τ| / d ^ 2 * |A - B| := by
  have hAp := hd.trans_le hA
  have hBp := hd.trans_le hB
  rw [show τ / A - τ / B = τ * (B - A) / (A * B) by field_simp, abs_div, abs_mul,
    abs_of_pos (mul_pos hAp hBp), abs_sub_comm B A]
  calc
    _ ≤ |τ| * |A - B| / (d * d) := div_le_div_of_nonneg_left (by positivity)
      (mul_pos hd hd) (mul_le_mul hA hB hd.le hAp.le)
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A uniform positive lower bound for the denominator gives an explicit Lipschitz constant
for the characteristic target. -/
theorem lipschitzOnWith_hopfLaxCharTarget_of_factor_ge {S : Set E} {a : E → ℝ} {p : E → E}
    {Ka Kp : ℝ≥0} {τ d M : ℝ} (ha : LipschitzOnWith Ka a S) (hp : LipschitzOnWith Kp p S)
    (hM : ∀ x ∈ S, ‖p x‖ ≤ M) (hd : 0 < d) (hD : ∀ x ∈ S, d ≤ hopfLaxCharFactor τ (a x)) :
    LipschitzOnWith (Real.toNNReal (1 + |τ| / d * Kp + (|τ| / d ^ 2 * (2 * |τ|) * Ka) * M))
      (fun x ↦ hopfLaxCharTarget τ (a x) (p x) x) S := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  let D (z : E) := hopfLaxCharFactor τ (a z)
  let c (z : E) := τ / D z
  have hcx : |c x| ≤ |τ| / d := by
    change |τ / hopfLaxCharFactor τ (a x)| ≤ _
    rw [abs_div, abs_of_pos (hd.trans_le (hD x hx))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hd (hD x hx)
  have hcxy : |c x - c y| ≤ |τ| / d ^ 2 * (2 * |τ|) * Ka * dist x y := by
    calc
      _ ≤ |τ| / d ^ 2 * |D x - D y| := abs_charQuotient_sub hd (hD x hx) (hD y hy)
      _ = |τ| / d ^ 2 * (2 * |τ| * |a x - a y|) := by simp only [D, abs_charFactor_sub]
      _ ≤ |τ| / d ^ 2 * (2 * |τ| * (Ka * dist x y)) := by
        gcongr
        simpa only [Real.dist_eq] using ha.dist_le_mul x hx y hy
      _ = _ := by ring
  have hsmul : dist (c x • p x) (c y • p y) ≤
      |τ| / d * (Kp * dist x y) + (|τ| / d ^ 2 * (2 * |τ|) * Ka * dist x y) * M := by
    calc
      _ ≤ dist (c x • p x) (c x • p y) + dist (c x • p y) (c y • p y) := dist_triangle _ _ _
      _ = |c x| * dist (p x) (p y) + |c x - c y| * ‖p y‖ := by
        simp only [dist_eq_norm, ← smul_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ _ := add_le_add (mul_le_mul hcx (hp.dist_le_mul x hx y hy) dist_nonneg (by positivity))
        (mul_le_mul hcxy (hM y hy) (norm_nonneg _) ((abs_nonneg _).trans hcxy))
  have hrad := lipschitzWith_radialArctan.dist_le_mul (c x • p x) (c y • p y)
  simp only [NNReal.coe_one, one_mul] at hrad
  exact (dist_add_add_le _ _ _ _).trans <| (add_le_add le_rfl (hrad.trans hsmul)).trans_eq (by ring)

omit [InnerProductSpace ℝ E] in
private theorem charGrowth_eq_norm (τ a : ℝ) (p : E) :
    hopfLaxCharGrowth τ a p = ‖(⟨hopfLaxCharFactor τ a, τ * ‖p‖⟩ : ℂ)‖ := by
  simp only [hopfLaxCharGrowth, Complex.norm_def, Complex.normSq_mk]
  congr 1
  ring

omit [InnerProductSpace ℝ E] in
/-- The radius is Lipschitz even where it vanishes. No denominator estimate is needed. -/
theorem lipschitzOnWith_hopfLaxCharGrowth {S : Set E} {a : E → ℝ} {p : E → E}
    {Ka Kp : ℝ≥0} (τ : ℝ) (ha : LipschitzOnWith Ka a S) (hp : LipschitzOnWith Kp p S) :
    LipschitzOnWith (Real.toNNReal (2 * |τ| * Ka + |τ| * Kp))
      (fun x ↦ hopfLaxCharGrowth τ (a x) (p x)) S := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  let z (x : E) : ℂ := ⟨hopfLaxCharFactor τ (a x), τ * ‖p x‖⟩
  rw [charGrowth_eq_norm, charGrowth_eq_norm]
  calc
    _ ≤ ‖z x - z y‖ := dist_norm_norm_le (z x) (z y)
    _ ≤ |(z x - z y).re| + |(z x - z y).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = 2 * |τ| * |a x - a y| + |τ| * |‖p x‖ - ‖p y‖| := by
      simp only [Complex.sub_re, Complex.sub_im, z, abs_charFactor_sub, ← mul_sub, abs_mul]
    _ ≤ 2 * |τ| * (Ka * dist x y) + |τ| * (Kp * dist x y) := by
      apply add_le_add (mul_le_mul_of_nonneg_left _ (by positivity)) (mul_le_mul_of_nonneg_left _ (abs_nonneg _))
      · simpa only [Real.dist_eq] using ha.dist_le_mul x hx y hy
      · exact (abs_norm_sub_norm_le _ _).trans (by
          simpa only [dist_eq_norm] using hp.dist_le_mul x hx y hy)
    _ = _ := by ring

/-- A spatial Lipschitz constant at source time `s` for elapsed time `τ` when the
characteristic factor has uniform lower bound `d > 0`. -/
noncomputable def hopfLaxCharacteristicMapLipBound (s τ d : ℝ) : ℝ≥0 :=
  let L := 1 / (s * (1 - s))
  let M := 1 / (2 * s * (1 - s))
  Real.toNNReal (1 + |τ| / d * L + (|τ| / d ^ 2 * (2 * |τ|) * M) * M)

omit [InnerProductSpace ℝ E] in
private theorem lipschitzWith_forward_profile {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) :
    LipschitzWith (Real.toNNReal (1 / (2 * s * (1 - s))))
      (fun x ↦ (forwardHopfLax s u x).toReal) := by
  have hD : 1 + 2 * s * (-1 / 2) = 1 - s := by ring
  have h := lipschitzWith_forwardHopfLax hs (hD.trans_gt (sub_pos.mpr hs')) hu
  rwa [hopfLaxLambda, hD, div_div, mul_comm (s * (1 - s)) 2, ← mul_assoc] at h

variable [FiniteDimensional ℝ E]

/-- The target is Lipschitz on every part of the contact set with a uniform positive
lower bound on the characteristic factor. -/
theorem lipschitzOnWith_hopfLaxCharacteristicMap_of_factor_ge {s t d : ℝ}
    (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u)
    {S : Set E} (hS : S ⊆ hopfLaxContactSet s u v) (hd : 0 < d)
    (hD : ∀ x ∈ S, d ≤ hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal) :
    LipschitzOnWith (hopfLaxCharacteristicMapLipBound s (t - s) d)
      (hopfLaxCharacteristicMap s t u) S := by
  have h := lipschitzOnWith_hopfLaxCharTarget_of_factor_ge
    (lipschitzWith_forward_profile hs hs' hu).lipschitzOnWith
    ((lipschitzOnWith_hopfLaxContactGradient hs hs' hu huv).mono hS)
    (fun _ hx ↦ norm_hopfLaxContactGradient_le_time_bound hs hs' hu huv (hS hx)) hd hD
  rw [show hopfLaxCharacteristicMap s t u =
    fun x ↦ hopfLaxCharTarget (t - s) (forwardHopfLax s u x).toReal (hopfLaxContactGradient s u x) x by
      funext x; rw [hopfLaxCharacteristicMap]]
  simpa only [hopfLaxCharacteristicMapLipBound,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (s * (1 - s))),
    Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (2 * s * (1 - s)))] using h

/-- For interior target times the characteristic map is globally Lipschitz on its contact set. -/
theorem lipschitzOnWith_hopfLaxCharacteristicMap {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    LipschitzOnWith (hopfLaxCharacteristicMapLipBound s (t - s) (min ((1 - t) / (1 - s)) (t / s)))
      (hopfLaxCharacteristicMap s t u) (hopfLaxContactSet s u v) :=
  lipschitzOnWith_hopfLaxCharacteristicMap_of_factor_ge hs hs' hu huv Subset.rfl
    (lt_min (div_pos (sub_pos.mpr ht') (sub_pos.mpr hs')) (div_pos ht hs))
    (fun x _ ↦ min_le_hopfLaxCharFactor_forward t hs hs' hu x)

/-- For every target time the characteristic is locally Lipschitz where its factor is positive. -/
theorem locallyLipschitzOn_hopfLaxCharacteristicMap {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (huv : v ≤ forwardHopfLax 1 u) :
    LocallyLipschitzOn (hopfLaxContactSet s u v ∩
      {x | 0 < hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal})
      (hopfLaxCharacteristicMap s t u) := by
  let D (z : E) := hopfLaxCharFactor (t - s) (forwardHopfLax s u z).toReal
  have hcont : Continuous D :=
    continuous_const.add (continuous_const.mul (lipschitzWith_forward_profile hs hs' hu).continuous)
  intro x hx
  have hpos : 0 < D x := hx.2
  let U := hopfLaxContactSet s u v ∩ {z | D x / 2 < D z}
  have hU : U ∈ 𝓝[hopfLaxContactSet s u v ∩ {z | 0 < D z}] x := by
    refine inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left) ?_
    exact mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hcont).mem_nhds (by dsimp; linarith))
  exact ⟨_, U, hU, lipschitzOnWith_hopfLaxCharacteristicMap_of_factor_ge
    hs hs' hu huv inter_subset_left (half_pos hpos) (fun z hz ↦ hz.2.le)⟩

/-- At the two physical endpoints the only excluded contacts are the corresponding static sites. -/
theorem locallyLipschitzOn_hopfLaxCharacteristicMap_endpoints {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hls : LowerSemicontinuous u) (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) :
    LocallyLipschitzOn (hopfLaxContactSet s u v \ hopfLaxCreationSet v)
      (hopfLaxCharacteristicMap s 0 u) ∧
    LocallyLipschitzOn (hopfLaxContactSet s u v \ hopfLaxAnnihilationSet u)
      (hopfLaxCharacteristicMap s 1 u) := by
  constructor <;> apply (locallyLipschitzOn_hopfLaxCharacteristicMap hs hs' hu huv).mono <;>
    intro x hx <;> refine ⟨hx.1, ?_⟩
  · have ht : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    apply lt_of_le_of_ne (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x)
    intro hz
    exact hx.2 (by simpa only [true_and, zero_ne_one, false_and, or_false] using
      (hopfLaxCharFactor_zero_iff_static hs hs' ht hu hls hus huv hx.1).mp hz.symm)
  · have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    apply lt_of_le_of_ne (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x)
    intro hz
    exact hx.2 (by simpa only [one_ne_zero, false_and, true_and, false_or] using
      (hopfLaxCharFactor_zero_iff_static hs hs' ht hu hls hus huv hx.1).mp hz.symm)

/-- The characteristic radius is Lipschitz on the whole source contact set, including points
whose radius vanishes at an endpoint. -/
theorem lipschitzOnWith_hopfLaxCharacteristicGrowth {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    LipschitzOnWith (Real.toNNReal (2 * |t - s| / (s * (1 - s))))
      (hopfLaxCharacteristicGrowth s t u) (hopfLaxContactSet s u v) := by
  have h := lipschitzOnWith_hopfLaxCharGrowth (t - s)
    (lipschitzWith_forward_profile hs hs' hu).lipschitzOnWith
    (lipschitzOnWith_hopfLaxContactGradient hs hs' hu huv)
  rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (s * (1 - s))),
    Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (2 * s * (1 - s)))] at h
  rw [show 2 * |t - s| * (1 / (2 * s * (1 - s))) + |t - s| * (1 / (s * (1 - s)))
    = 2 * |t - s| / (s * (1 - s)) by field_simp [hs.ne', (sub_pos.mpr hs').ne']; ring] at h
  rw [show hopfLaxCharacteristicGrowth s t u =
    fun x ↦ hopfLaxCharGrowth (t - s) (forwardHopfLax s u x).toReal (hopfLaxContactGradient s u x) by
      funext x; rw [hopfLaxCharacteristicGrowth]]
  exact h

/-- A uniform upper bound for the squared radius on the closed time interval and the
whole source contact set. -/
theorem hopfLaxCharacteristicGrowth_sq_le {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharacteristicGrowth s t u x ^ 2 ≤
      (1 + 2 * max (1 / (2 * (1 - s))) (1 / (2 * s))) ^ 2 + (1 / (2 * s * (1 - s))) ^ 2 := by
  have hτ : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hlo, hhi⟩ := forwardHopfLax_toReal_bounds hs hs' hu x
  have ha : |(forwardHopfLax s u x).toReal| ≤ max (1 / (2 * (1 - s))) (1 / (2 * s)) := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa only [neg_div] using hlo),
      hhi.trans (le_max_right _ _)⟩
  have hD : |hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal| ≤
      1 + 2 * max (1 / (2 * (1 - s))) (1 / (2 * s)) := by
    unfold hopfLaxCharFactor
    calc
      _ ≤ |(1 : ℝ)| + |2 * (t - s) * (forwardHopfLax s u x).toReal| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_one, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h := mul_le_mul (mul_le_mul_of_nonneg_left hτ zero_le_two) ha
          (abs_nonneg _) (by norm_num)
        simpa only [mul_one] using add_le_add (le_refl 1) h
  have hp := norm_hopfLaxContactGradient_le_time_bound hs hs' hu huv hx
  rw [hopfLaxCharacteristicGrowth, hopfLaxCharGrowth_sq]
  apply add_le_add
  · exact sq_le_sq.mpr (hD.trans (le_abs_self _))
  · calc
      _ = (|t - s| * ‖hopfLaxContactGradient s u x‖) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ (1 / (2 * s * (1 - s))) ^ 2 := by
        apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
        simpa only [one_mul] using mul_le_mul hτ hp (norm_nonneg _) zero_le_one

omit [FiniteDimensional ℝ E] in
/-- Pointwise bounds on the absolute potential and gradient norm give the uniform
radius estimate in (4.44) for the full physical time interval. -/
theorem hopfLaxCharacteristicGrowth_sq_le_of_bounds [CompleteSpace E] {s t A B : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) {u : E → EReal} {x : E}
    (hA : |(forwardHopfLax s u x).toReal| ≤ A) (hB : ‖hopfLaxContactGradient s u x‖ ≤ B) :
    hopfLaxCharacteristicGrowth s t u x ^ 2 ≤ (1 + 2 * A) ^ 2 + B ^ 2 := by
  have hτ : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hfactor : |hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal| ≤ 1 + 2 * A := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    simpa only [mul_one] using add_le_add (le_refl 1)
      (mul_le_mul (mul_le_mul_of_nonneg_left hτ zero_le_two) hA (abs_nonneg _) (by norm_num))
  have hgrad : |(t - s) * ‖hopfLaxContactGradient s u x‖| ≤ B := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    simpa only [one_mul] using mul_le_mul hτ hB (norm_nonneg _) zero_le_one
  rw [hopfLaxCharacteristicGrowth, hopfLaxCharGrowth_sq, ← mul_pow]
  exact add_le_add (sq_le_sq.mpr (hfactor.trans (le_abs_self _)))
    (sq_le_sq.mpr (hgrad.trans (le_abs_self _)))

/-- At each interior source time a single finite bound controls the radii for every target
time in the closed physical interval and every contact point. -/
theorem exists_uniform_bound_hopfLaxCharacteristicGrowth {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 1, ∀ x ∈ hopfLaxContactSet s u v, hopfLaxCharacteristicGrowth s t u x ≤ M :=
  ⟨_, fun _ ht _ hx ↦ Real.le_sqrt_of_sq_le (hopfLaxCharacteristicGrowth_sq_le hs hs' ht hu huv hx)⟩

end EVIPaper
