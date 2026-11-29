module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.ConeTangent
public import EVIPaper.Found.G.PhysicalChordGeodesic
public import EVIPaper.Found.G.GramAngles
import Mathlib.Tactic

/-! codex. Right tangents of all physical-cone geodesics starting above the apex. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Filter Real Set Topology Sec2 Sec5
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- A short, positive initial subinterval has positive endpoint radii and base
separation strictly below π, whatever the original terminal point. -/
theorem exists_short_initial_chord (o : E) {γ : ℝ → PhysicalCone E}
    (hγ : IsGeodesic γ) (hR : 0 < radius (γ 0)) :
    ∃ T ∈ Ioc (0 : ℝ) 1, 0 < radius (γ T) ∧
      dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ T)) < π := by
  let L := dist (γ 0) (γ 1)
  let R := radius (γ 0)
  have hL : 0 < L + 1 := by dsimp [L]; positivity
  let T := min 1 (R / (L + 1))
  have hT : T ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min zero_lt_one (div_pos hR hL), min_le_left _ _⟩
  have he := (le_div_iff₀ hL).mp (min_le_right 1 (R / (L + 1)))
  change T * (L+1) ≤ R at he
  have hsmall : dist (γ 0) (γ T) < R := by
    rw [hγ.dist_zero_left ⟨hT.1.le, hT.2⟩]
    change T * L < R
    linarith only [he, hT.1]
  have hsq := (sq_lt_sq₀ dist_nonneg hR.le).mpr hsmall
  have hc := dist_sq_baseWithDefault o (γ 0) (γ T)
  refine ⟨T, hT, ?_, ?_⟩
  · by_contra! hn
    rw [hn.antisymm (radius_nonneg _)] at hc
    nlinarith only [hc, hsq]
  · by_contra! hfar
    rw [min_eq_right hfar, cos_pi] at hc
    nlinarith only [hc, hsq, mul_nonneg hR.le (radius_nonneg (γ T)), sq_nonneg (radius (γ T))]

/-- All actual cone geodesics at positive source radius have one-sided derivatives
of the radial and base coordinates. Values away from the initial interval are unrestricted. -/
theorem exists_geodesic_right_tangent (o : E) {γ : ℝ → PhysicalCone E}
    (hγ : IsGeodesic γ) (hR : 0 < radius (γ 0)) :
    ∃ (p : ℝ) (u : E), HasDerivWithinAt (fun t ↦ radius (γ t)) p (Ioi 0) 0 ∧
      HasDerivWithinAt (fun t ↦ baseWithDefault o (γ t)) u (Ioi 0) 0 := by
  obtain ⟨T, hT, hr₁, hπ⟩ := exists_short_initial_chord o hγ hR
  let δ := fun t : ℝ ↦ γ (t*T)
  have hδ : IsGeodesic δ := by
    simpa [δ] using hγ.reparam zero_mem_unit (show T ∈ Icc (0 : ℝ) 1 from ⟨hT.1.le, hT.2⟩)
  let x := baseWithDefault o (γ 0)
  let y := baseWithDefault o (γ T)
  let θ := dist x y
  let e := θ⁻¹ • (y-x)
  let W := fun t : ℝ ↦ centeredChord (radius (γ 0)) (radius (γ T)) θ (t/T)
  have hcoord (t : ℝ) (ht : t ∈ Icc 0 T) :
      0 < (W t).re ∧ radius (γ t) = ‖W t‖ ∧
        baseWithDefault o (γ t) = x + ((W t).arg + θ/2) • e := by
    have hq : t/T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.1.le, (div_le_one hT.1).mpr ht.2⟩
    have h := geodesic_centeredChord_coordinates o hδ (by simpa [δ] using hR)
      (by simpa [δ] using hr₁) (by simpa [δ] using hπ) hq
    simpa only [δ, zero_mul, one_mul, div_mul_cancel₀ t hT.1.ne'] using h
  have hre₀ := (hcoord 0 ⟨le_rfl, hT.1.le⟩).1
  have hre : DifferentiableAt ℝ (fun t : ℝ ↦ (W t).re) 0 := by
    simp only [W, centeredChord_re]
    fun_prop
  have him : DifferentiableAt ℝ (fun t : ℝ ↦ (W t).im) 0 := by
    simp only [W, centeredChord_im]
    fun_prop
  let ξ (t : ℝ) := x + (arctan ((W t).im / (W t).re) + θ/2) • e
  have hbase : DifferentiableAt ℝ ξ 0 := by
    dsimp only [ξ]
    have hang : DifferentiableAt ℝ (fun t : ℝ ↦ arctan ((W t).im / (W t).re)) 0 :=
      (differentiableAt_arctan _).comp 0 (him.div hre hre₀.ne')
    fun_prop
  have hrad : DifferentiableAt ℝ (fun t : ℝ ↦ ‖W t‖) 0 := by
    simp only [Complex.norm_def, Complex.normSq_apply, ← sq]
    have ha : (W 0).re ^ 2 + (W 0).im ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hre₀) (sq_nonneg _)).ne'
    fun_prop (disch := exact ha)
  have hbaseEq (t : ℝ) (ht : t ∈ Icc 0 T) : baseWithDefault o (γ t) = ξ t := by
    obtain ⟨hre', _, hx⟩ := hcoord t ht
    have harg : arctan ((W t).im / (W t).re) = (W t).arg := by
      rw [← Complex.tan_arg]
      exact arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hre'))
        (Complex.arg_lt_pi_div_two_iff.mpr (.inl hre'))
    simpa only [ξ, harg] using hx
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Icc (0 : ℝ) T :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 T from Ioo_mem_nhdsGT hT.1).mono
      fun _ h ↦ ⟨h.1.le, h.2.le⟩
  refine ⟨_, _, hrad.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
    (hnear.mono fun t ht ↦ (hcoord t ht).2.1) (hcoord 0 ⟨le_rfl, hT.1.le⟩).2.1,
    hbase.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
      (hnear.mono fun t ht ↦ hbaseEq t ht) (hbaseEq 0 ⟨le_rfl, hT.1.le⟩)⟩

/-- The metric speed equals the Euclidean length of the pair consisting of the
radial derivative and the base derivative scaled by the initial radius. -/
theorem tangent_norm_eq_speed (o : E) {γ : ℝ → PhysicalCone E} (hγ : IsGeodesic γ)
    {p : ℝ} {u : E} (hr : HasDerivWithinAt (fun t ↦ radius (γ t)) p (Ioi 0) 0)
    (hx : HasDerivWithinAt (fun t ↦ baseWithDefault o (γ t)) u (Ioi 0) 0) :
    √(p ^ 2 + radius (γ 0) ^ 2 * ‖u‖ ^ 2) = dist (γ 0) (γ 1) := by
  have h := (tendsto_Theta_of_right_coordinate_derivatives o γ γ rfl hr hr hx hx).liminf_eq
  change upProd γ γ = p*p + radius (γ 0)^2 * ⟪u, u⟫_ℝ at h
  rw [upProd_self_eq_sq hγ, real_inner_self_eq_norm_sq, ← sq p] at h
  rw [← h, sqrt_sq dist_nonneg]

/-- The comparison cosine has the normalized tangent product as a joint right
limit. For zero speeds Lean's real division extends the identity by zero. -/
theorem tendsto_comparisonCos_of_tangents (o : E) {γ η : ℝ → PhysicalCone E}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h₀ : γ 0 = η 0) {p q : ℝ} {u v : E}
    (hγr : HasDerivWithinAt (fun t ↦ radius (γ t)) p (Ioi 0) 0)
    (hηr : HasDerivWithinAt (fun t ↦ radius (η t)) q (Ioi 0) 0)
    (hγx : HasDerivWithinAt (fun t ↦ baseWithDefault o (γ t)) u (Ioi 0) 0)
    (hηx : HasDerivWithinAt (fun t ↦ baseWithDefault o (η t)) v (Ioi 0) 0) :
    Tendsto (fun z : ℝ × ℝ ↦
      (dist (γ 0) (γ z.1)^2 + dist (η 0) (η z.2)^2 - dist (γ z.1) (η z.2)^2) /
        (2 * dist (γ 0) (γ z.1) * dist (η 0) (η z.2))) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 ((p*q + radius (γ 0)^2 * ⟪u, v⟫_ℝ) / (dist (γ 0) (γ 1) * dist (η 0) (η 1)))) := by
  have h := tendsto_Theta_of_right_coordinate_derivatives o γ η h₀ hγr hηr hγx hηx
  apply (h.div_const (dist (γ 0) (γ 1) * dist (η 0) (η 1))).congr'
  filter_upwards [eventually_dbl_mem] with z hz
  rw [Theta, hγ.dist_zero_left ⟨hz.1.1.le, hz.1.2⟩, hη.dist_zero_left ⟨hz.2.1.le, hz.2.2⟩,
    div_div]
  congr 1
  ring

/-- The liminf defining the upper product is a genuine joint limit for every
pair of geodesics at positive radius, including stationary paths. -/
theorem tendsto_Theta_upProd_of_radius_pos {γ η : ℝ → PhysicalCone E}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h₀ : γ 0 = η 0) (hR : 0 < radius (γ 0)) :
    Tendsto (fun st : ℝ × ℝ ↦ Theta γ η st.1 st.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (upProd γ η)) := by
  obtain ⟨p, u, hp, hu⟩ := exists_geodesic_right_tangent (0 : E) hγ hR
  obtain ⟨q, v, hq, hv⟩ := exists_geodesic_right_tangent (0 : E) hη (h₀ ▸ hR)
  have h := tendsto_Theta_of_right_coordinate_derivatives (0 : E) γ η h₀ hp hq hu hv
  unfold upProd
  rw [h.liminf_eq]
  exact h

/-- The complete upper-product matrix is positive semidefinite. Every real
coefficient and every geodesic speed is allowed. -/
theorem sum_upProd_nonneg_of_radius_pos (z : PhysicalCone E) (hR : 0 < radius z)
    {m : ℕ} {γ : Fin m → ℝ → PhysicalCone E} (hγ : ∀ i, IsGeodesic (γ i))
    (h₀ : ∀ i, γ i 0 = z) (c : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * upProd (γ i) (γ j) := by
  classical
  let o := baseWithDefault (0 : E) z
  choose p U hp hU using fun i ↦
    exists_geodesic_right_tangent o (hγ i) (show 0 < radius (γ i 0) from (h₀ i) ▸ hR)
  have hterm (i j : Fin m) : upProd (γ i) (γ j) = p i * p j + radius z ^ 2 * ⟪U i, U j⟫_ℝ := by
    have hstart := (h₀ i).trans (h₀ j).symm
    have h := (tendsto_Theta_of_right_coordinate_derivatives o (γ i) (γ j) hstart
      (hp i) (hp j) (hU i) (hU j)).liminf_eq
    change upProd (γ i) (γ j) = p i * p j + radius (γ i 0)^2 * ⟪U i, U j⟫_ℝ at h
    simpa only [h₀ i] using h
  have hsum : ‖∑ i, c i • U i‖^2 = ∑ i, ∑ j, c i * c j * ⟪U i, U j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (U j) (U i)]
  have hs : (∑ i, c i * p i)^2 = ∑ i, ∑ j, (c i * p i) * (c j * p j) := by
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  calc
    0 ≤ (∑ i, c i * p i)^2 + radius z ^ 2 * ‖∑ i, c i • U i‖ ^ 2 := by positivity
    _ = _ := by
      rw [hs, hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hterm]
      ring

/-- The two positive-source label hypotheses used by the integrated HK Gram theorem. -/
theorem tangent_gram_of_radius_pos (z : PhysicalCone E) (hR : 0 < radius z)
    {m : ℕ} {γ : Fin m → ℝ → PhysicalCone E} (hγ : ∀ i, IsGeodesic (γ i))
    (h₀ : ∀ i, γ i 0 = z) :
    (∀ i j, Tendsto (fun st : ℝ × ℝ ↦ Theta (γ i) (γ j) st.1 st.2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (upProd (γ i) (γ j)))) ∧
    ∀ c : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * upProd (γ i) (γ j) :=
  ⟨fun i j ↦ tendsto_Theta_upProd_of_radius_pos (hγ i) (hγ j) ((h₀ i).trans (h₀ j).symm)
    ((h₀ i) ▸ hR), sum_upProd_nonneg_of_radius_pos z hR hγ h₀⟩

/-- The finite normalized Gram condition in the project's upper-angle convention. -/
theorem gramLAC_of_radius_pos (z : PhysicalCone E) (hR : 0 < radius z) (m : ℕ) :
    GramLAC m z := by
  intro γ hγ h₀ hL b _
  rw [weighted_cosine_sum_eq_upProd_sum hγ h₀ hL]
  exact sum_upProd_nonneg_of_radius_pos z hR hγ h₀ _


end EVIPaper.PhysicalCone
