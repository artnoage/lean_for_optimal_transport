module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

/-!
# A common gradient at contact

codex, 2026-11-21. A semiconcave upper function and a semiconvex lower function
have a common gradient wherever they agree. The two curvature constants stay
with their respective functions, as in the corrected LMS23 equation (4.40).
-/

@[expose] public section

namespace EVIPaper

open Asymptotics Filter InnerProductSpace Set
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The global upper and lower quadratic support inequalities at a contact. -/
def ContactSandwichAt (upper lower : E → ℝ) (A B : ℝ) (x g : E) : Prop :=
  ∀ y, upper y - upper x - A / 2 * ‖y - x‖ ^ 2 ≤ ⟪g, y - x⟫_ℝ ∧
    ⟪g, y - x⟫_ℝ ≤ lower y - lower x + B / 2 * ‖y - x‖ ^ 2

/-- The common quadratic error is little-o of the increment for both functions. -/
theorem ContactSandwichAt.hasGradientAt [CompleteSpace E] {upper lower : E → ℝ} {A B : ℝ}
    {x g : E} (h : ContactSandwichAt upper lower A B x g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hord : ∀ y, lower y ≤ upper y) (hx : lower x = upper x) :
    HasGradientAt upper g x ∧ HasGradientAt lower g x := by
  have grad (f : E → ℝ) (hf : f x = upper x) (hl : ∀ y, lower y ≤ f y)
      (hu : ∀ y, f y ≤ upper y) : HasGradientAt f g x := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    apply (IsBigO.of_bound ((A + B) / 2) ?_).trans_isLittleO (isLittleO_norm_pow_id one_lt_two)
    filter_upwards [] with z
    obtain ⟨h₁, h₂⟩ := h (x + z)
    simp only [add_sub_cancel_left, hx] at h₁ h₂
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z‖), hf]
    apply abs_le.mpr
    constructor <;> nlinarith only [h₁, h₂, hl (x + z), hu (x + z),
      mul_nonneg hA (sq_nonneg ‖z‖), mul_nonneg hB (sq_nonneg ‖z‖)]
  exact ⟨grad upper rfl hord (fun _ ↦ le_rfl), grad lower hx (fun _ ↦ le_rfl) hord⟩

/-- A finite convex function on the whole space has a subgradient at each point. -/
theorem exists_subgradient_of_convexOn_univ [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (x : E) :
    ∃ p : E, ∀ y, ⟪p, y - x⟫_ℝ ≤ f y - f x := by
  let W := {q : E × ℝ | q.1 ∈ (univ : Set E) ∧ f q.1 < q.2}
  have hW : IsOpen W := by
    have hcont := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    simpa only [W, mem_univ, true_and, Function.comp_def] using
      isOpen_lt (hcont.comp continuous_fst) continuous_snd
  have hnot : (x, f x) ∉ W := fun h ↦ (lt_irrefl _) h.2
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hf.convex_strict_epigraph hW hnot
  let H := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let c := L (0, 1)
  have repr (y : E) (s : ℝ) : L (y, s) = H y + s * c := by
    have he : (y, s) = (y, (0 : ℝ)) + s • ((0, 1) : E × ℝ) := by ext <;> simp
    rw [he, map_add, map_smul]
    rfl
  have hc : 0 < c := by
    have h := hL (x, f x + 1) ⟨mem_univ _, by linarith⟩
    rw [repr, repr] at h
    linarith
  refine ⟨(-c⁻¹) • (toDual ℝ E).symm H, fun y ↦ ?_⟩
  have hlim : Tendsto (fun s : ℝ ↦ L (y, s)) (𝓝[>] (f y)) (𝓝 (L (y, f y))) :=
    (L.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
  have habove : ∀ᶠ s in 𝓝[>] (f y), f y < s := self_mem_nhdsWithin
  have hb : L (x, f x) ≤ L (y, f y) :=
    ge_of_tendsto hlim (habove.mono fun s hs ↦ (hL (y, s) ⟨mem_univ _, hs⟩).le)
  rw [repr, repr] at hb
  rw [real_inner_smul_left, toDual_symm_apply, map_sub]
  calc
    _ = (H x - H y) / c := by ring
    _ ≤ _ := (div_le_iff₀ hc).mpr (by linarith)

/-- Translating a convex subgradient gives the lower quadratic support of the original
semiconvex function at the same point. -/
theorem exists_quadratic_subgradient_of_convexOn [FiniteDimensional ℝ E] {f : E → ℝ} {B : ℝ}
    (hf : ConvexOn ℝ univ (fun y ↦ f y + B / 2 * ‖y‖ ^ 2)) (x : E) :
    ∃ g : E, ∀ y, ⟪g, y - x⟫_ℝ ≤ f y - f x + B / 2 * ‖y - x‖ ^ 2 := by
  obtain ⟨q, hq⟩ := exists_subgradient_of_convexOn_univ hf x
  refine ⟨q - B • x, fun y ↦ ?_⟩
  have h := hq y
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    simpa using norm_add_sq_real x (y - x)
  rw [hnorm] at h
  rw [inner_sub_left, real_inner_smul_left]
  linarith

/-- A finite semiconcave function has a global upper quadratic support at each point. -/
theorem exists_quadratic_supergradient_of_concaveOn [FiniteDimensional ℝ E] {f : E → ℝ} {A : ℝ}
    (hf : ConcaveOn ℝ univ (fun y ↦ f y - A / 2 * ‖y‖ ^ 2)) (x : E) :
    ∃ g : E, ∀ y, f y - f x - A / 2 * ‖y - x‖ ^ 2 ≤ ⟪g, y - x⟫_ℝ := by
  have hn : ConvexOn ℝ univ (fun y ↦ -f y + A / 2 * ‖y‖ ^ 2) := by
    convert hf.neg using 1
    funext y
    simp only [Pi.neg_apply]
    ring
  obtain ⟨q, hq⟩ := exists_quadratic_subgradient_of_convexOn (f := fun y ↦ -f y) hn x
  refine ⟨-q, fun y ↦ ?_⟩
  rw [inner_neg_left]
  linarith only [hq y]

private theorem eq_zero_of_linear_le_quadratic {b c : ℝ} (h : ∀ t : ℝ, t * b ≤ c * t ^ 2) :
    b = 0 := by
  have hmin : IsLocalMin (fun t : ℝ ↦ c * t ^ 2 - t * b) 0 :=
    .of_forall (fun t ↦ by simpa using sub_nonneg.mpr (h t))
  have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ 2 - t * b) (-b) 0 := by
    simpa [Pi.sub_def] using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul c).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const b)
  simpa using hmin.hasDerivAt_eq_zero hd

/-- LMS23 (4.40). On a finite-dimensional real Hilbert space the two quadratic supports
at a contact determine a unique slope. -/
theorem existsUnique_contactSandwichAt [FiniteDimensional ℝ E] {upper lower : E → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ConcaveOn ℝ univ (fun y ↦ upper y - A / 2 * ‖y‖ ^ 2))
    (hl : ConvexOn ℝ univ (fun y ↦ lower y + B / 2 * ‖y‖ ^ 2))
    (hord : ∀ y, lower y ≤ upper y) {x : E} (hx : lower x = upper x) :
    ∃! g : E, ContactSandwichAt upper lower A B x g := by
  obtain ⟨g, below⟩ := exists_quadratic_subgradient_of_convexOn hl x
  obtain ⟨g', above⟩ := exists_quadratic_supergradient_of_concaveOn hu x
  have heq : g = g' := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    apply eq_zero_of_linear_le_quadratic (c := (A + B) / 2 * ‖g - g'‖ ^ 2)
    intro t
    let v := t • (g - g')
    have hb := below (x + v)
    have ha := above (x + v)
    simp only [add_sub_cancel_left, hx, v, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at ha hb
    rw [inner_sub_left]
    linarith only [ha, hb, hord (x + v)]
  have hs : ContactSandwichAt upper lower A B x g :=
    fun y ↦ ⟨heq ▸ above y, below y⟩
  refine ⟨g, hs, fun v hv ↦ ?_⟩
  exact (ContactSandwichAt.hasGradientAt hv hA hB hord hx).1.unique
    (hs.hasGradientAt hA hB hord hx).1

end EVIPaper
