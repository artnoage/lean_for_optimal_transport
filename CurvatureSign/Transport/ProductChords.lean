module

public import CurvatureSign.Transport.CommonCost
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Synchronous particle chords for interaction energies

Use the squared-sum metric on the pair of particles. Adding the two CAT(0)
comparisons characterizes the synchronous interpolation along every
ordinary product geodesic, so weak convexity applies to that interpolation.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped ENNReal

variable {Y : Type*} [MetricSpace Y]

/-- Squared distance in the L² metric on a pair of arbitrary metric spaces. -/
theorem product_dist_sq {Z : Type*} [MetricSpace Z] (p q : WithLp 2 (Y × Z)) :
    dist p q^2 = dist p.fst q.fst^2 + dist p.snd q.snd^2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

variable [GeodesicSpace Y]

/-- The synchronized chord of two particle pairs in the squared-sum metric. -/
noncomputable def productChord (p q : WithLp 2 (Y × Y)) (t : ℝ) : WithLp 2 (Y × Y) :=
  WithLp.toLp 2 (baseChord p.fst q.fst t,baseChord p.snd q.snd t)

theorem productChord_between (p q : WithLp 2 (Y × Y)) :
    IsGeodesicBetween (productChord p q) p q := by
  have X := baseChord_between p.fst q.fst
  have Y' := baseChord_between p.snd q.snd
  have h₀ : productChord p q 0 = p := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext X.2.1 Y'.2.1
  have h₁ : productChord p q 1 = q := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext X.2.2 Y'.2.2
  refine ⟨⟨fun s hs t ht ↦ ?_⟩,h₀,h₁⟩
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [h₀,h₁,mul_pow,product_dist_sq,product_dist_sq]
  change dist (baseChord p.fst q.fst s) (baseChord p.fst q.fst t)^2 +
    dist (baseChord p.snd q.snd s) (baseChord p.snd q.snd t)^2 = _
  rw [X.1.dist_eq s hs t ht,Y'.1.dist_eq s hs t ht,X.2.1,X.2.2,Y'.2.1,Y'.2.2]
  ring

/-- The synchronous chord obeys the strong point-on-side inequality for
every observer in the product space. -/
theorem productChord_anchor_sq (C : CAT0On (univ : Set Y)) (o p q : WithLp 2 (Y × Y))
    {t : ℝ} (ht : t ∈ Icc 0 1) : dist o (productChord p q t)^2 ≤
      (1-t)*dist o p^2+t*dist o q^2-t*(1-t)*dist p q^2 := by
  simp only [product_dist_sq]
  exact le_trans (add_le_add (cat0_anchor_sq C o.fst (baseChord_between p.fst q.fst) ht)
    (cat0_anchor_sq C o.snd (baseChord_between p.snd q.snd) ht)) (le_of_eq (by ring))

/-- The endpoint inequality for an extended interaction on the L² product
holds on the synchronous chord of the selected particles. -/
theorem product_energy_on_chord (C : CAT0On (univ : Set Y)) {K : WithLp 2 (Y × Y) → EReal}
    {lam : ℝ} (hc : MSConvex K lam) {p q : WithLp 2 (Y × Y)}
    (hp : p ∈ dom K) (hq : q ∈ dom K) {t : ℝ} (ht : t ∈ Icc 0 1) :
    K (productChord p q t) ≤ (((1-t)*(K p).toReal+t*(K q).toReal-
      lam/2*t*(1-t)*(dist p.fst q.fst^2+dist p.snd q.snd^2) : ℝ) : EReal) := by
  obtain ⟨η,hη,hE⟩ := hc p hp q hq
  have E := hE (hη.2.1.symm ▸ hp) (hη.2.2.symm ▸ hq) t ht
  rw [hη.2.1,hη.2.2,product_dist_sq] at E
  have B := productChord_anchor_sq C (η t) p q ht
  have L := hη.1.dist_eq t ht 0 zero_mem_unit
  have R := hη.1.dist_eq t ht 1 one_mem_unit
  rw [zero_sub,abs_neg,abs_of_nonneg ht.1,hη.2.1,hη.2.2] at L
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2),hη.2.1,hη.2.2] at R
  rw [L,R] at B
  have eq : η t = productChord p q t := dist_le_zero.mp (le_of_sq_le_sq
    (by nlinarith only [B]) (by norm_num))
  rwa [← eq]

end CurvatureSign.Transport

