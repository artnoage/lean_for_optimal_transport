module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.ConeAngularProjection
public import EVIPaper.Found.G.PositiveChord

/-! # The correspondence between cone and base geodesics at positive endpoint radii

For a base angle strictly between zero and π, the sector lift is a bijection on
geodesics restricted to [0,1]. Its inverse uses the sine time change of
Laschos–Mielke, Theorem 2.7. No existence of base geodesics is assumed.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Real Sec3

/-- Geodesics with fixed endpoints, identified by their values on the parameter interval. -/
def GeodesicTrace {X : Type*} [PseudoMetricSpace X] (p q : X) :=
  {f : Icc (0 : ℝ) 1 → X // ∃ γ : ℝ → X, IsGeodesicBetween γ p q ∧
    ∀ t : Icc (0 : ℝ) 1, γ t = f t}

namespace MetricCone

/-- For arbitrary positive endpoint radii, the sine time change projects a cone geodesic.
This existence assertion allows a pseudometric base. -/
theorem project_positive_geodesic {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]
    (K : MetricCone P C) {p q : P} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < dist p q) (hπ : dist p q < π) {γ : ℝ → C}
    (hγ : IsGeodesicBetween γ (K.scale a p) (K.scale b q)) :
    ∃ σ : ℝ → P, IsGeodesicBetween σ p q ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      K.scale (PositiveChord.radius a b (dist p q) t) (σ t) =
        γ (PositiveChord.parameter a b (dist p q) t) := by
  obtain ⟨h0, h1⟩ := PositiveChord.parameter_ends (b := b) ha hL hπ
  exact K.project_chord_by_angle ha.le hb.le hγ h0 h1 fun _ ht ↦
    PositiveChord.coordinates ha hb hL hπ ht

variable {P C : Type*} [MetricSpace P] [PseudoMetricSpace C] (K : MetricCone P C)
variable {p q : P} {a b : ℝ}

/-- Lift a geodesic trace by the sector map along the affine planar chord. -/
noncomputable def positiveGeodesicLift (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < dist p q) (hπ : dist p q < π) (σ : GeodesicTrace p q) :
    GeodesicTrace (K.scale a p) (K.scale b q) :=
  let z t := sectorMap K σ.property.choose (seg (polar 0 a) (polar (dist p q) b) t)
  ⟨fun t ↦ z t, z, isGeodesicBetween_lift K σ.property.choose_spec.1 hL hπ ha hb, fun _ ↦ rfl⟩

/-- In angular time the lifted point has the prescribed positive radius and base coordinate. -/
theorem positiveGeodesicLift_at_angle (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < dist p q) (hπ : dist p q < π) (σ : GeodesicTrace p q) (t : Icc (0 : ℝ) 1) :
    (K.positiveGeodesicLift ha hb hL hπ σ).val
        ⟨PositiveChord.parameter a b (dist p q) t, (PositiveChord.coordinates ha hb hL hπ t.2).1⟩ =
      K.scale (PositiveChord.radius a b (dist p q) t) (σ.val t) := by
  obtain ⟨_, hr, hw⟩ := PositiveChord.coordinates ha hb hL hπ t.2
  have hθ : (t : ℝ) * dist p q ∈ Icc (0 : ℝ) (dist p q) :=
    ⟨mul_nonneg t.2.1 hL.le, mul_le_of_le_one_left hL.le t.2.2⟩
  change sectorMap K σ.property.choose _ = _
  rw [hw, sectorMap_polar K σ.property.choose_spec.1.dist_endpoints hπ.le hr hθ,
    mul_div_cancel_right₀ _ hL.ne', σ.property.choose_spec.2 t]

/-- Every cone trace has a unique base trace, without any assumption that the base is geodesic. -/
theorem positiveGeodesicLift_bijective (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < dist p q) (hπ : dist p q < π) :
    Function.Bijective (K.positiveGeodesicLift ha hb hL hπ) := by
  constructor
  · intro σ τ h
    apply Subtype.ext
    funext t
    obtain ⟨hu, hr, _⟩ := PositiveChord.coordinates ha hb hL hπ t.2
    apply K.scale_injective_of_pos hr
    exact (K.positiveGeodesicLift_at_angle ha hb hL hπ σ t).symm.trans <|
      (congrArg (fun ζ : GeodesicTrace (K.scale a p) (K.scale b q) ↦ ζ.val ⟨_, hu⟩) h).trans
        (K.positiveGeodesicLift_at_angle ha hb hL hπ τ t)
  · intro ζ
    obtain ⟨γ, hγ, hζ⟩ := ζ.property
    obtain ⟨σ, hσ, hrep⟩ := K.project_positive_geodesic ha hb hL hπ hγ
    let σI : GeodesicTrace p q := ⟨fun t ↦ σ t, σ, hσ, fun _ ↦ rfl⟩
    refine ⟨σI, Subtype.ext ?_⟩
    funext w
    obtain ⟨t, ht, e⟩ := (PositiveChord.parameter_bijOn ha hb hL hπ).surjOn w.2
    let v : Icc (0 : ℝ) 1 := ⟨t, ht⟩
    have ev : (⟨_, (PositiveChord.coordinates ha hb hL hπ v.2).1⟩ : Icc (0 : ℝ) 1) = w :=
      Subtype.ext e
    calc
      _ = _ := congrArg (K.positiveGeodesicLift ha hb hL hπ σI).val ev.symm
      _ = _ := K.positiveGeodesicLift_at_angle ha hb hL hπ σI v
      _ = γ (PositiveChord.parameter a b (dist p q) t) := hrep t ht
      _ = _ := by rw [e, hζ w]

/-- Laschos–Mielke, Theorems 2.6–2.7 for positive radii and angle in (0,π).
Geodesics on each side are distinguished only by their values on [0,1]. -/
noncomputable def positiveGeodesicEquiv (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < dist p q) (hπ : dist p q < π) :
    GeodesicTrace p q ≃ GeodesicTrace (K.scale a p) (K.scale b q) :=
  Equiv.ofBijective _ (K.positiveGeodesicLift_bijective ha hb hL hπ)

/-- Formula (2.12) recovers the angular geodesic of a given cone geodesic, with radius (2.13). -/
theorem positiveGeodesicEquiv_symm_at_angle (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < dist p q) (hπ : dist p q < π) (γ : GeodesicTrace (K.scale a p) (K.scale b q))
    (t : Icc (0 : ℝ) 1) :
    K.scale (PositiveChord.radius a b (dist p q) t) (((K.positiveGeodesicEquiv ha hb hL hπ).symm γ).val t) =
      γ.val ⟨PositiveChord.parameter a b (dist p q) t, (PositiveChord.coordinates ha hb hL hπ t.2).1⟩ := by
  let e := K.positiveGeodesicEquiv ha hb hL hπ
  have h := (K.positiveGeodesicLift_at_angle ha hb hL hπ (e.symm γ) t).symm
  change _ = (e (e.symm γ)).val _ at h
  simpa only [Equiv.apply_symm_apply] using h

end MetricCone

end EVIPaper.Sec2
