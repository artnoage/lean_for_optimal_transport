module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.GramAngles
public import EVIPaper.Found.G.SphereAngleLimit
import Mathlib.Tactic

/-! codex. Positive-weight Gram transfer from radius one of an abstract metric
cone to its base. All upper products use the project's joint positive filter. -/

@[expose] public section

namespace EVIPaper.SphereAngle

open Sec2 Sec3 Sec5 UnitChord Real Set Filter
open scoped Topology

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]

theorem isGeodesic_shorten {γ : ℝ → P} (hγ : IsGeodesic γ) {ε : ℝ} (hε : ε ∈ Icc 0 1) :
    IsGeodesic (fun s ↦ γ (ε * s)) := by
  simpa only [zero_add, sub_zero, mul_comm] using hγ.reparam zero_mem_unit hε

/-- The upper-angle cosine after a positive shortening does not exceed the
original cosine. This direction alone suffices for positive Gram weights. -/
theorem cos_upAngle_shorten_le {γ η : ℝ → P}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0)
    (hL : 0 < dist (γ 0) (γ 1)) (hM : 0 < dist (η 0) (η 1))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    cos (upAngle (fun s ↦ γ (ε * s)) (fun t ↦ η (ε * t))) ≤ cos (upAngle γ η) := by
  have hγ' := isGeodesic_shorten hγ ⟨hε.le, hε₁⟩
  have hη' := isGeodesic_shorten hη ⟨hε.le, hε₁⟩
  have h0' : (fun s ↦ γ (ε * s)) 0 = (fun t ↦ η (ε * t)) 0 := by simpa using h0
  have hp : Tendsto (fun s : ℝ ↦ s / ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh : ContinuousAt (fun s : ℝ ↦ s / ε) 0 := continuousAt_id.div_const ε
      simpa only [zero_div] using hh.tendsto.mono_left nhdsWithin_le_nhds
    · have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
      exact hI.mono (fun _ hs ↦ div_pos hs.1 hε)
  have hc : upProd (fun s ↦ γ (ε * s)) (fun t ↦ η (ε * t)) ≤
      0 + ε ^ 2 * upProd γ η := by
    apply upProd_le_affine_of_theta_pullback hγ hη h0 hγ' hη' h0' hp hp (sq_pos_of_pos hε)
    filter_upwards [eventually_dbl_mem] with u hu
    have he (z : ℝ) : ε * (z / ε) = z := by field_simp
    apply le_of_eq
    unfold Theta
    simp only [mul_zero, he, zero_add]
    field_simp
  have hdγ : dist (γ (ε * 0)) (γ (ε * 1)) = ε * dist (γ 0) (γ 1) := by
    simpa only [mul_zero, mul_one] using hγ.dist_zero_left ⟨hε.le, hε₁⟩
  have hdη : dist (η (ε * 0)) (η (ε * 1)) = ε * dist (η 0) (η 1) := by
    simpa only [mul_zero, mul_one] using hη.dist_zero_left ⟨hε.le, hε₁⟩
  rw [upProd_eq_cos_upAngle hγ' hη' h0' (by rw [hdγ]; positivity)
    (by rw [hdη]; positivity), upProd_eq_cos_upAngle hγ hη h0 hL hM] at hc
  rw [hdγ, hdη] at hc
  apply le_of_mul_le_mul_left (a := ε ^ 2 * (dist (γ 0) (γ 1) * dist (η 0) (η 1))) _
    (by positivity)
  nlinarith only [hc]

private theorem gram_bound_of_cone (K : MetricCone P C) {m : ℕ} {x : P}
    (hGram : GramLAC m (K.scale 1 x)) (γ : Fin m → ℝ → P)
    (hγ : ∀ i, IsGeodesic (γ i)) (h0 : ∀ i, γ i 0 = x)
    (hL : ∀ i, 0 < dist (γ i 0) (γ i 1)) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ε < 1 / 2) :
    0 ≤ (∑ i, b i * tan (ε * dist (γ i 0) (γ i 1) / 2)) ^ 2 +
      ∑ i, ∑ j, b i * b j * cos (upAngle (γ i) (γ j)) := by
  have hε₁ : ε ≤ 1 := by linarith only [hε₂]
  let σ : Fin m → ℝ → P := fun i s ↦ γ i (ε * s)
  let φ : Fin m → ℝ := fun i ↦ ε * dist (γ i 0) (γ i 1)
  have hσ (i : Fin m) : IsGeodesic (σ i) := isGeodesic_shorten (hγ i) ⟨hε.le, hε₁⟩
  have hlen (i : Fin m) : dist (σ i 0) (σ i 1) = φ i := by
    simpa only [σ, φ, mul_zero, mul_one] using (hγ i).dist_zero_left ⟨hε.le, hε₁⟩
  have hφ (i : Fin m) : 0 < φ i ∧ φ i < π / 2 := by
    constructor
    · exact mul_pos hε (hL i)
    · have h := mul_le_mul_of_nonneg_left (K.dist_le_pi (γ i 0) (γ i 1)) hε.le
      have hh := mul_lt_mul_of_pos_right hε₂ pi_pos
      dsimp [φ]
      linarith only [h, hh]
  have hφπ (i : Fin m) : φ i < π := by linarith only [(hφ i).2, pi_pos]
  have hc (i : Fin m) : 0 < cos (φ i / 2) := cos_half_pos (hφ i).1.le (hφπ i)
  let z : Fin m → ℝ → C := fun i ↦ lift K (σ i) 1
  have hz (i : Fin m) : IsGeodesicBetween (z i) (K.scale 1 (σ i 0)) (K.scale 1 (σ i 1)) :=
    isGeodesicBetween_lift_equal K (hσ i) (by rw [hlen]; exact (hφ i).1)
      (by rw [hlen]; exact hφπ i) zero_lt_one
  have hz0 (i : Fin m) : z i 0 = K.scale 1 x := by
    rw [(hz i).2.1]
    simp only [σ, mul_zero, h0 i]
  have hzpos (i : Fin m) : 0 < dist (z i 0) (z i 1) := by
    rw [(hz i).2.1, (hz i).2.2, K.dist_unit_eq_two_sin, hlen]
    exact mul_pos zero_lt_two (sin_half_pos (hφ i).1 (hφπ i))
  have hcomp (i j : Fin m) : cos (upAngle (z i) (z j)) ≤
      sin (φ i / 2) * sin (φ j / 2) +
        cos (φ i / 2) * cos (φ j / 2) * cos (upAngle (γ i) (γ j)) := by
    have he : σ i 0 = σ j 0 := by simp only [σ, mul_zero, h0 i, h0 j]
    have h := cos_upAngle_lift_le K (hσ i) (hσ j) he
      (by rw [hlen]; exact (hφ i).1) (by rw [hlen]; exact (hφ j).1)
      (by rw [hlen, hlen]; linarith only [(hφ i).2, (hφ j).2])
    dsimp only at h
    rw [hlen, hlen] at h
    have hs := cos_upAngle_shorten_le (hγ i) (hγ j) ((h0 i).trans (h0 j).symm)
      (hL i) (hL j) hε hε₁
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hs (mul_nonneg (hc i).le (hc j).le)))
  let w : Fin m → ℝ := fun i ↦ b i / cos (φ i / 2)
  have hw (i : Fin m) : 0 < w i := div_pos (hb i) (hc i)
  have hnon := hGram z (fun i ↦ (hz i).1) hz0 hzpos w hw
  have hsum : (∑ i, ∑ j, w i * w j * cos (upAngle (z i) (z j))) ≤
      ∑ i, ∑ j, w i * w j * (sin (φ i / 2) * sin (φ j / 2) +
        cos (φ i / 2) * cos (φ j / 2) * cos (upAngle (γ i) (γ j))) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (hcomp i j) (mul_nonneg (hw i).le (hw j).le)
  have he : (∑ i, ∑ j, w i * w j * (sin (φ i / 2) * sin (φ j / 2) +
        cos (φ i / 2) * cos (φ j / 2) * cos (upAngle (γ i) (γ j)))) =
      (∑ i, b i * tan (φ i / 2)) ^ 2 +
        ∑ i, ∑ j, b i * b j * cos (upAngle (γ i) (γ j)) := by
    calc
      _ = ∑ i, ∑ j, ((b i * tan (φ i / 2)) * (b j * tan (φ j / 2)) +
          b i * b j * cos (upAngle (γ i) (γ j))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [w]
        rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
        field_simp [(hc i).ne', (hc j).ne']
      _ = _ := by
        rw [pow_two, Finset.sum_mul_sum]
        simp only [Finset.sum_add_distrib]
  exact (hnon.trans hsum).trans_eq he

/-- C5.abstract for every finite family, including the empty family: positive
Gram inequalities at radius one of a metric cone imply the same inequalities
at the base point. The hypothesis is the Section 5 GramLAC predicate. -/
theorem gramLAC_base_of_cone (K : MetricCone P C) {m : ℕ} {x : P}
    (hGram : GramLAC m (K.scale 1 x)) : GramLAC m x := by
  intro γ hγ h0 hL b hb
  let G := ∑ i, ∑ j, b i * b j * cos (upAngle (γ i) (γ j))
  have hterm (i : Fin m) : Tendsto (fun ε : ℝ ↦ b i *
      tan (ε * dist (γ i 0) (γ i 1) / 2)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have ht : ContinuousAt (fun ε : ℝ ↦ b i * tan (ε * dist (γ i 0) (γ i 1) / 2)) 0 := by
      have ha : ContinuousAt (fun ε : ℝ ↦ ε * dist (γ i 0) (γ i 1) / 2) 0 := by fun_prop
      exact continuousAt_const.mul
        ((continuousAt_tan.mpr (by norm_num)).comp ha)
    simpa using ht.tendsto
  have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hterm i)
  have hlim : Tendsto (fun ε : ℝ ↦ (∑ i, b i * tan (ε * dist (γ i 0) (γ i 1) / 2)) ^ 2 + G)
      (𝓝[>] (0 : ℝ)) (𝓝 G) := by
    simpa using ((hsum.pow 2).add_const G).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  have hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  exact hI.mono (fun _ hε ↦ gram_bound_of_cone K hGram γ hγ h0 hL b hb hε.1 hε.2)

/-- The three-direction consequence is the exact upper-angle LAC predicate. -/
theorem lac_base_of_gram_cone (K : MetricCone P C) {x : P}
    (hGram : GramLAC 3 (K.scale 1 x)) : LAC x :=
  (gramLAC_base_of_cone K hGram).lac

end EVIPaper.SphereAngle
