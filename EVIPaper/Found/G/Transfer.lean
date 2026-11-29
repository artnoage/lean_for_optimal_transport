module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

/- Migration to foundations: codex, 2026-11-17. Names and proof bodies preserved. -/

public import Mathlib
public import EVIPaper.Found.G.Geodesic
public import EVIPaper.Found.G.Convexity
public import EVIPaper.Found.G.Cone
public import EVIPaper.Found.G.HKAlgebra
public import EVIPaper.Found.G.Planar

/-!
# Section 3.2: the transfer theorem (`tr:T1`) on an abstract metric cone

Paper: `sec-transfer.tex`, the radial derivative `tr:eq-Dr`, Theorem `tr:T1`, Remark
`tr:rem-scope`.

Everything here is proved from the Sec2 interface `MetricCone P C` alone (the cone identity
and the constant-speed property of geodesics), as claimed in Remark `tr:rem-scope`.

* `radialDeriv K φ ν` — the radial derivative `D_r φ(ν)` of a functional `φ : C → EReal` at
  the unit point over `ν`: `rightDerivAtOne (r ↦ φ (K.scale r ν))`, i.e. the lower limit of
  `(φ((1+h)² ν) - φ(ν))/h` as `h ↓ 0` (recall `K.scale r ν = r² ν`).
* `sectorMap K ν` — the map `ι(r e^{iθ}) = K.scale r (ν(θ/δ))`, `δ = dist (ν 0) (ν 1)`,
  defined on all of `ℂ` through `‖z‖` and `Complex.arg z`.
* `dist_sectorMap` — `ι` is an isometry on the closed sector of opening `δ ∈ (0,π)`.
* `isGeodesic_sectorMap_comp`, `isGeodesic_sectorMap_seg` — `ι` maps geodesics of the plane
  lying in the closed sector, in particular segments between points of the closed sector,
  to geodesics of the cone.
* `exists_chord` — the chord: a geodesic of the cone between the unit points over `ν 0`
  and `ν 1` which meets every ray over `ν t` at a radius in `[cos(δ/2), 1]`.
* `isGeodesicBetween_lift`, `tr_lift_unique`, `dist_scale_eq_dist_polar`,
  `radius_sectorMap` — Lemma `tr:lift`: the lifted segment is a geodesic of the cone, and
  uniqueness of the cone geodesic gives uniqueness of the base geodesic.
* `tr_T1` — Theorem `tr:T1`; `tr_T1_of_baseDiam` (base diameter `≤ π/2`); `tr_T1_HK` (the
  paper's setting: an `HKSpace` with a `Sphere`).

## Differences from the paper's statement

1. `D_r` is the `liminf` of the difference quotient (see `Sec3/Planar.lean`); it equals the
   paper's limit whenever that exists, which is the case under the hypotheses of `tr:T1`.
2. The abstract cone has base diameter `≤ π`; the theorem needs
   `dist (ν 0) (ν 1) < π`, which is automatic for `SHK ≤ π/2` (`tr_T1_of_baseDiam`).
3. The codomain `(-∞,+∞]` is the hypothesis `NeverBot φ`.
-/

@[expose] public section

namespace EVIPaper.Sec3

open Set Filter Topology
open EVIPaper.Sec2

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]

/-- **The radial derivative `D_r φ(ν)`** (`tr:eq-Dr`) of a functional `φ` on the cone at the
unit point over `ν`: the lower limit of `(φ(scale (1+h) ν) - φ(scale 1 ν))/h` as `h ↓ 0`.
For measures `scale (1+h) ν = (1+h)² ν`. -/
noncomputable def radialDeriv (K : MetricCone P C) (φ : C → EReal) (ν : P) : EReal :=
  rightDerivAtOne (fun r : ℝ => φ (K.scale r ν))

/-- A lower semicontinuous function takes the same value at two points at distance zero. -/
theorem lsc_eq_of_dist_eq_zero {φ : C → EReal} (hφ : LowerSemicontinuous φ) {x y : C}
    (h : dist x y = 0) : φ x = φ y := by
  have aux : ∀ x y : C, dist x y = 0 → φ x ≤ φ y := by
    intro x y hxy
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (hφ x c hc)
    exact H (by rw [dist_comm, hxy]; exact hε)
  exact le_antisymm (aux x y h) (aux y x (by rw [dist_comm]; exact h))

/-- **The sector map** `ι(r e^{iθ}) = scale r (ν(θ/δ))`, `δ = dist (ν 0) (ν 1)`, written
with `r = ‖z‖` and `θ = arg z`. -/
noncomputable def sectorMap (K : MetricCone P C) (ν : ℝ → P) (z : ℂ) : C :=
  K.scale ‖z‖ (ν (Complex.arg z / dist (ν 0) (ν 1)))

section Sector

variable (K : MetricCone P C) {ν : ℝ → P} {δ : ℝ}

/-- `ι(r e^{iθ}) = scale r (ν(θ/δ))` for `r > 0`, `θ ∈ [0,δ]`, `δ ≤ π`. -/
theorem sectorMap_polar (hδ : dist (ν 0) (ν 1) = δ) (hδπ : δ ≤ Real.pi) {θ r : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Icc (0 : ℝ) δ) :
    sectorMap K ν (polar θ r) = K.scale r (ν (θ / δ)) := by
  unfold sectorMap
  rw [hδ, norm_polar θ hr.le, arg_polar hr hθ.1 (hθ.2.trans hδπ)]

/-- **The sector map is an isometry** on the closed sector of opening
`δ = dist (ν 0) (ν 1) > 0` over a geodesic `ν` of the base: by the cone identity and
constant speed, `dist (ι z) (ι w) = |z - w|`. -/
theorem dist_sectorMap (hν : IsGeodesic ν) (hδ : dist (ν 0) (ν 1) = δ) (hδ0 : 0 < δ)
    {z w : ℂ} (hz : z ∈ closedSector δ) (hw : w ∈ closedSector δ) :
    dist (sectorMap K ν z) (sectorMap K ν w) = dist z w := by
  obtain ⟨hz0, hz1⟩ := arg_mem_of_mem_closedSector hδ0 hz
  obtain ⟨hw0, hw1⟩ := arg_mem_of_mem_closedSector hδ0 hw
  refine eq_of_sq_eq_sq dist_nonneg dist_nonneg ?_
  have hmem : ∀ {α : ℝ}, 0 ≤ α → α ≤ δ → α / δ ∈ Icc (0 : ℝ) 1 :=
    fun h0 h1 => ⟨div_nonneg h0 hδ0.le, (div_le_one hδ0).2 h1⟩
  have hdν : dist (ν (Complex.arg z / δ)) (ν (Complex.arg w / δ))
      = |Complex.arg w - Complex.arg z| := by
    rw [hν.dist_eq _ (hmem hz0 hz1) _ (hmem hw0 hw1), hδ, ← sub_div, abs_div, abs_of_pos hδ0]
    field_simp
  have e : dist z w ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2
      - 2 * ‖z‖ * ‖w‖ * Real.cos (Complex.arg z - Complex.arg w) := by
    have h := dist_polar_sq (Complex.arg z) (Complex.arg w) ‖z‖ ‖w‖
    rwa [← eq_polar_arg_norm z, ← eq_polar_arg_norm w] at h
  unfold sectorMap
  rw [hδ, K.dist_sq _ _ _ _ (norm_nonneg z) (norm_nonneg w), hdν, Real.cos_abs, e,
    ← Real.cos_neg (Complex.arg w - Complex.arg z), neg_sub]

/-- The sector map is continuous on the closed sector. -/
theorem continuousOn_sectorMap (hν : IsGeodesic ν) (hδ : dist (ν 0) (ν 1) = δ) (hδ0 : 0 < δ) :
    ContinuousOn (sectorMap K ν) (closedSector δ) := by
  have hL : LipschitzOnWith 1 (sectorMap K ν) (closedSector δ) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    rw [dist_sectorMap K hν hδ hδ0 hz hw]
    simp
  exact hL.continuousOn

/-- **Images of planar geodesics are geodesics of the cone**: if `γ` is a geodesic of the
plane lying in the closed sector, then `ι ∘ γ` is a geodesic of the cone. -/
theorem isGeodesic_sectorMap_comp (hν : IsGeodesic ν) (hδ : dist (ν 0) (ν 1) = δ)
    (hδ0 : 0 < δ) {γ : ℝ → ℂ} (hγ : IsGeodesic γ)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ closedSector δ) :
    IsGeodesic (fun u : ℝ => sectorMap K ν (γ u)) := by
  refine ⟨fun s hs t ht => ?_⟩
  show dist (sectorMap K ν (γ s)) (sectorMap K ν (γ t))
      = |t - s| * dist (sectorMap K ν (γ 0)) (sectorMap K ν (γ 1))
  rw [dist_sectorMap K hν hδ hδ0 (hmem s hs) (hmem t ht),
    dist_sectorMap K hν hδ hδ0 (hmem 0 zero_mem_unit) (hmem 1 one_mem_unit)]
  exact hγ.dist_eq s hs t ht

/-- **Images of planar segments are geodesics of the cone**: for `a, b` in the closed
sector, `u ↦ ι((1-u)a + ub)` is a geodesic of the cone. -/
theorem isGeodesic_sectorMap_seg (hν : IsGeodesic ν) (hδ : dist (ν 0) (ν 1) = δ)
    (hδ0 : 0 < δ) {a b : ℂ} (ha : a ∈ closedSector δ) (hb : b ∈ closedSector δ) :
    IsGeodesic (fun u : ℝ => sectorMap K ν (seg a b u)) :=
  isGeodesic_sectorMap_comp K hν hδ hδ0 (isGeodesic_seg a b)
    (fun u hu => (convex_closedSector δ) ha hb (sub_nonneg.2 hu.2) hu.1 (by ring))

end Sector

/-- Along a base geodesic of length zero, a lower semicontinuous functional on the cone is
constant on the unit points. -/
theorem eq_unit_of_length_zero (K : MetricCone P C) {φ : C → EReal}
    (hlsc : LowerSemicontinuous φ) {ν : ℝ → P} (hν : IsGeodesic ν)
    (h0 : dist (ν 0) (ν 1) = 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    φ (K.scale 1 (ν u)) = φ (K.scale 1 (ν 0)) := by
  refine lsc_eq_of_dist_eq_zero hlsc ?_
  have hd : dist (ν u) (ν 0) = 0 := by
    rw [dist_comm, hν.dist_zero_left hu, h0, mul_zero]
  have h2 := K.dist_unit_sq (ν u) (ν 0)
  rw [hd, Real.cos_zero] at h2
  exact (pow_eq_zero_iff two_ne_zero).1 (by rw [h2]; ring)

/-- **The chord over a base geodesic.**  For a base geodesic `ν` of length `δ ∈ (0,π)` there
is a geodesic of the cone from `scale 1 (ν 0)` to `scale 1 (ν 1)` (the image of the planar
chord) which meets the ray over every `ν t`, `t ∈ [0,1]`, at a radius
`ρ ∈ [cos(δ/2), 1]`. -/
theorem exists_chord (K : MetricCone P C) {ν : ℝ → P} (hν : IsGeodesic ν)
    (hpos : 0 < dist (ν 0) (ν 1)) (hlen : dist (ν 0) (ν 1) < Real.pi) :
    ∃ γ : ℝ → C, IsGeodesic γ ∧ γ 0 = K.scale 1 (ν 0) ∧ γ 1 = K.scale 1 (ν 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ,
        Real.cos (dist (ν 0) (ν 1) / 2) ≤ ρ ∧ ρ ≤ 1 ∧ γ u = K.scale ρ (ν t) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, dist (ν 0) (ν 1) = δ := ⟨_, rfl⟩
  rw [hδ] at hpos hlen ⊢
  have hπ := Real.pi_pos
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) δ := ⟨le_rfl, hpos.le⟩
  have hmδ : δ ∈ Icc (0 : ℝ) δ := ⟨hpos.le, le_rfl⟩
  refine ⟨fun u : ℝ => sectorMap K ν (seg (polar 0 1) (polar δ 1) u),
    isGeodesic_sectorMap_seg K hν hδ hpos (polar_mem_closedSector hlen.le zero_le_one hm0)
      (polar_mem_closedSector hlen.le zero_le_one hmδ), ?_, ?_, ?_⟩
  · show sectorMap K ν (seg (polar 0 1) (polar δ 1) 0) = K.scale 1 (ν 0)
    rw [seg_zero, sectorMap_polar K hδ hlen.le one_pos hm0, zero_div]
  · show sectorMap K ν (seg (polar 0 1) (polar δ 1) 1) = K.scale 1 (ν 1)
    rw [seg_one, sectorMap_polar K hδ hlen.le one_pos hmδ, div_self hpos.ne']
  · intro t ht
    have hθ : δ * t ∈ Icc (0 : ℝ) δ :=
      ⟨mul_nonneg hpos.le ht.1, mul_le_of_le_one_right hpos.le ht.2⟩
    obtain ⟨u, hu, ρ, hρ0, hρ1, hseg⟩ := chord_point hpos hlen hθ
    have hcos : 0 < Real.cos (δ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    refine ⟨u, hu, ρ, hρ0, hρ1, ?_⟩
    show sectorMap K ν (seg (polar 0 1) (polar δ 1) u) = K.scale ρ (ν t)
    rw [hseg, sectorMap_polar K hδ hlen.le (lt_of_lt_of_le hcos hρ0) hθ,
      mul_div_cancel_left₀ t hpos.ne']

/-- **Theorem `tr:T1` (transfer of convexity)** on an abstract metric cone.
Let `φ : C → (-∞,+∞]` be lower semicontinuous and strongly geodesically `Λ`-convex on the
cone.  Let `ν` be a geodesic of the base of length `< π` with `φ` finite at the unit points
over `ν t`, `t ∈ [0,1]`, and radial derivative `D_r φ(ν t) ≤ Cst` there.  Then the
restriction `ν' ↦ φ (scale 1 ν')` of `φ` to the base is `(Λ - Cst)`-convex along `ν`. -/
theorem tr_T1 (K : MetricCone P C) {φ : C → EReal} {Λ Cst : ℝ}
    (hlsc : LowerSemicontinuous φ) (hbot : NeverBot φ)
    (hconv : StronglyGeodesicallyConvex φ Λ)
    {ν : ℝ → P} (hν : IsGeodesic ν) (hlen : dist (ν 0) (ν 1) < Real.pi)
    (hfin : ∀ t ∈ Icc (0 : ℝ) 1, K.scale 1 (ν t) ∈ dom φ)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, radialDeriv K φ (ν t) ≤ (Cst : EReal)) :
    IsLamConvexAlong (fun ν' : P => φ (K.scale 1 ν')) (Λ - Cst) ν := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, dist (ν 0) (ν 1) = δ := ⟨_, rfl⟩
  rcases (dist_nonneg : 0 ≤ dist (ν 0) (ν 1)).eq_or_lt with h0 | h0
  · -- length zero: `φ ∘ scale 1 ∘ ν` is constant on `[0,1]`
    have heq : ∀ u ∈ Icc (0 : ℝ) 1, φ (K.scale 1 (ν u)) = φ (K.scale 1 (ν 0)) :=
      fun u hu => eq_unit_of_length_zero K hlsc hν h0.symm hu
    intro s hs t ht _ _ θ hθ
    show φ (K.scale 1 (ν ((1 - θ) * s + θ * t))) ≤
      (((1 - θ) * (φ (K.scale 1 (ν s))).toReal + θ * (φ (K.scale 1 (ν t))).toReal
        - (Λ - Cst) / 2 * θ * (1 - θ) * (t - s) ^ 2 * dist (ν 0) (ν 1) ^ 2 : ℝ) : EReal)
    rw [heq _ (convexComb_mem_unit hs ht hθ), heq s hs, heq t ht, ← h0,
      ← EReal.coe_toReal (ne_of_lt (hfin 0 zero_mem_unit)) (hbot _), EReal.toReal_coe,
      EReal.coe_le_coe_iff]
    exact le_of_eq (by ring)
  · -- positive length: read `φ` in the planar sector and apply Lemma `tr:planar`
    have hδ0 : 0 < δ := hδ ▸ h0
    have hδπ : δ < Real.pi := hδ ▸ hlen
    have hι : ∀ {θ r : ℝ}, 0 < r → θ ∈ Icc (0 : ℝ) δ →
        sectorMap K ν (polar θ r) = K.scale r (ν (θ / δ)) :=
      fun hr hθ => sectorMap_polar K hδ hδπ.le hr hθ
    have hdiv : ∀ θ ∈ Icc (0 : ℝ) δ, θ / δ ∈ Icc (0 : ℝ) 1 :=
      fun θ hθ => ⟨div_nonneg hθ.1 hδ0.le, (div_le_one hδ0).2 hθ.2⟩
    have hsub := sector_subset_closedSector hδπ.le
    have planar : ConvexOn ℝ (Icc (0 : ℝ) δ)
        (fun θ : ℝ => (φ (sectorMap K ν (polar θ 1))).toReal - (Λ - Cst) / 2 * θ ^ 2) := by
      refine tr_planar hδπ (Φ := fun z : ℂ => φ (sectorMap K ν z)) (fun z _ => hbot _) ?_ ?_ ?_ ?_
      · exact (hlsc.lowerSemicontinuousOn univ).comp
          ((continuousOn_sectorMap K hν hδ hδ0).mono hsub) (mapsTo_univ _ _)
      · intro a ha b hb h0' h1' t ht
        have ha' := hsub ha
        have hb' := hsub hb
        have geo := isGeodesic_sectorMap_seg K hν hδ hδ0 ha' hb'
        have h := (hconv _ geo h0' h1').endpointInequality h0' h1' t ht
        have hd := dist_sectorMap K hν hδ hδ0
          (z := seg a b 0) (w := seg a b 1) (by rw [seg_zero]; exact ha')
          (by rw [seg_one]; exact hb')
        show φ (sectorMap K ν (seg a b t)) ≤
          (((1 - t) * (φ (sectorMap K ν (seg a b 0))).toReal
            + t * (φ (sectorMap K ν (seg a b 1))).toReal
            - Λ / 2 * t * (1 - t) * dist (seg a b 0) (seg a b 1) ^ 2 : ℝ) : EReal)
        rw [← hd]
        exact h
      · intro θ hθ
        show φ (sectorMap K ν (polar θ 1)) < ⊤
        rw [hι one_pos hθ]
        exact hfin _ (hdiv θ hθ)
      · intro θ hθ
        have h := hD (θ / δ) (hdiv θ hθ)
        unfold radialDeriv at h
        rw [rightDerivAtOne_congr (ψ' := fun r : ℝ => φ (K.scale r (ν (θ / δ))))
          (fun r hr => by
            show φ (sectorMap K ν (polar θ r)) = φ (K.scale r (ν (θ / δ)))
            rw [hι hr hθ])]
        exact h
    refine isLamConvexAlong_of_convexOn hfin (fun t _ => hbot _) ?_
    have hι1 : ∀ u ∈ Icc (0 : ℝ) 1, sectorMap K ν (polar (δ * u) 1) = K.scale 1 (ν u) := by
      intro u hu
      rw [hι one_pos ⟨mul_nonneg hδ0.le hu.1, mul_le_of_le_one_right hδ0.le hu.2⟩,
        mul_div_cancel_left₀ u hδ0.ne']
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : δ * x ∈ Icc (0 : ℝ) δ :=
      ⟨mul_nonneg hδ0.le hx.1, mul_le_of_le_one_right hδ0.le hx.2⟩
    have hy' : δ * y ∈ Icc (0 : ℝ) δ :=
      ⟨mul_nonneg hδ0.le hy.1, mul_le_of_le_one_right hδ0.le hy.2⟩
    have hxy : a * x + b * y ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
    have h := planar.2 hx' hy' ha hb hab
    simp only [smul_eq_mul] at h
    have e1 : a * (δ * x) + b * (δ * y) = δ * (a * x + b * y) := by ring
    rw [e1, hι1 x hx, hι1 y hy, hι1 _ hxy] at h
    show (φ (K.scale 1 (ν (a * x + b * y)))).toReal
          - (Λ - Cst) / 2 * dist (ν 0) (ν 1) ^ 2 * (a * x + b * y) ^ 2
        ≤ a * ((φ (K.scale 1 (ν x))).toReal - (Λ - Cst) / 2 * dist (ν 0) (ν 1) ^ 2 * x ^ 2)
          + b * ((φ (K.scale 1 (ν y))).toReal - (Λ - Cst) / 2 * dist (ν 0) (ν 1) ^ 2 * y ^ 2)
    rw [hδ]
    linarith

/-- **Theorem `tr:T1`** for a cone whose base has diameter at most `π/2` (as `SHK`): no
length hypothesis on the geodesic is needed. -/
theorem tr_T1_of_baseDiam (K : MetricCone P C) (hP : BaseDiamLeHalfPi P) {φ : C → EReal}
    {Λ Cst : ℝ} (hlsc : LowerSemicontinuous φ) (hbot : NeverBot φ)
    (hconv : StronglyGeodesicallyConvex φ Λ)
    {ν : ℝ → P} (hν : IsGeodesic ν)
    (hfin : ∀ t ∈ Icc (0 : ℝ) 1, K.scale 1 (ν t) ∈ dom φ)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, radialDeriv K φ (ν t) ≤ (Cst : EReal)) :
    IsLamConvexAlong (fun ν' : P => φ (K.scale 1 ν')) (Λ - Cst) ν :=
  tr_T1 K hlsc hbot hconv hν
    (lt_of_le_of_lt (hP (ν 0) (ν 1)) (by linarith [Real.pi_pos])) hfin hD

/-! ### Lemma `tr:lift`: unique geodesics on the cone and on the base -/

/-- `|z(1) - z(0)| = HK(μ₀, μ₁)` in Lemma `tr:lift`: the cone distance of `r₀² ν₀` and
`r₁² ν₁` is the planar distance of `r₀` and `r₁ e^{iδ}`, `δ = dist ν₀ ν₁`. -/
theorem dist_scale_eq_dist_polar (K : MetricCone P C) (ν₀ ν₁ : P) {r0 r1 : ℝ} (hr0 : 0 ≤ r0)
    (hr1 : 0 ≤ r1) :
    dist (K.scale r0 ν₀) (K.scale r1 ν₁) = dist (polar 0 r0) (polar (dist ν₀ ν₁) r1) := by
  refine eq_of_sq_eq_sq dist_nonneg dist_nonneg ?_
  rw [K.dist_sq r0 r1 ν₀ ν₁ hr0 hr1, dist_polar_sq, zero_sub, Real.cos_neg]

/-- The radius of `ι z` is `|z|` (`Γ_t(Ω) = |z(t)|²` in `tr:eq-lift`). -/
theorem radius_sectorMap (K : MetricCone P C) [Nonempty P] (ν : ℝ → P) (z : ℂ) :
    K.radius (sectorMap K ν z) = ‖z‖ :=
  K.radius_scale _ (norm_nonneg z)

/-- **Lemma `tr:lift`, the lifted segment.**  For a base geodesic `σ` from `ν₀` to `ν₁` of
length `δ ∈ (0,π)` and radii `r₀, r₁ > 0`, the image under the sector map of the planar
segment from `r₀` to `r₁ e^{iδ}` is a geodesic of the cone from `r₀² ν₀` to `r₁² ν₁`. -/
theorem isGeodesicBetween_lift (K : MetricCone P C) {ν₀ ν₁ : P} {σ : ℝ → P}
    (hσ : IsGeodesicBetween σ ν₀ ν₁) (hpos : 0 < dist ν₀ ν₁) (hlen : dist ν₀ ν₁ < Real.pi)
    {r0 r1 : ℝ} (hr0 : 0 < r0) (hr1 : 0 < r1) :
    IsGeodesicBetween
      (fun t : ℝ => sectorMap K σ (seg (polar 0 r0) (polar (dist ν₀ ν₁) r1) t))
      (K.scale r0 ν₀) (K.scale r1 ν₁) := by
  have hδ : dist (σ 0) (σ 1) = dist ν₀ ν₁ := hσ.dist_endpoints
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) (dist ν₀ ν₁) := ⟨le_rfl, hpos.le⟩
  have hmδ : dist ν₀ ν₁ ∈ Icc (0 : ℝ) (dist ν₀ ν₁) := ⟨hpos.le, le_rfl⟩
  refine ⟨isGeodesic_sectorMap_seg K hσ.1 hδ hpos
    (polar_mem_closedSector hlen.le hr0.le hm0) (polar_mem_closedSector hlen.le hr1.le hmδ),
    ?_, ?_⟩
  · show sectorMap K σ (seg (polar 0 r0) (polar (dist ν₀ ν₁) r1) 0) = K.scale r0 ν₀
    rw [seg_zero, sectorMap_polar K hδ hlen.le hr0 hm0, zero_div, hσ.2.1]
  · show sectorMap K σ (seg (polar 0 r0) (polar (dist ν₀ ν₁) r1) 1) = K.scale r1 ν₁
    rw [seg_one, sectorMap_polar K hδ hlen.le hr1 hmδ, div_self hpos.ne', hσ.2.2]

/-- **Lemma `tr:lift`, uniqueness.**  Let `ν₀, ν₁` be base points at distance
`δ ∈ (0,π)` and `r₀, r₁ > 0`.  If the cone has only one geodesic from `r₀² ν₀` to
`r₁² ν₁`, then the base has at most one geodesic from `ν₀` to `ν₁`: any two agree on
`[0,1]` up to distance zero (equality in a metric space). -/
theorem tr_lift_unique (K : MetricCone P C) {ν₀ ν₁ : P} {r0 r1 : ℝ} (hr0 : 0 < r0)
    (hr1 : 0 < r1) (hpos : 0 < dist ν₀ ν₁) (hlen : dist ν₀ ν₁ < Real.pi)
    (huniq : ∀ Γ Γ' : ℝ → C, IsGeodesicBetween Γ (K.scale r0 ν₀) (K.scale r1 ν₁) →
      IsGeodesicBetween Γ' (K.scale r0 ν₀) (K.scale r1 ν₁) →
      ∀ t ∈ Icc (0 : ℝ) 1, Γ t = Γ' t)
    {σ σ' : ℝ → P} (hσ : IsGeodesicBetween σ ν₀ ν₁) (hσ' : IsGeodesicBetween σ' ν₀ ν₁) :
    ∀ s ∈ Icc (0 : ℝ) 1, dist (σ s) (σ' s) = 0 := by
  intro s hs
  have hπ := Real.pi_pos
  have hθ : dist ν₀ ν₁ * s ∈ Icc (0 : ℝ) (dist ν₀ ν₁) :=
    ⟨mul_nonneg hpos.le hs.1, mul_le_of_le_one_right hpos.le hs.2⟩
  obtain ⟨u, hu, ρ, hρ, hseg⟩ := segment_point hpos hlen hr0 hr1 hθ
  have h := huniq _ _ (isGeodesicBetween_lift K hσ hpos hlen hr0 hr1)
    (isGeodesicBetween_lift K hσ' hpos hlen hr0 hr1) u hu
  have h' : sectorMap K σ (seg (polar 0 r0) (polar (dist ν₀ ν₁) r1) u)
      = sectorMap K σ' (seg (polar 0 r0) (polar (dist ν₀ ν₁) r1) u) := h
  rw [hseg, sectorMap_polar K hσ.dist_endpoints hlen.le hρ hθ,
    sectorMap_polar K hσ'.dist_endpoints hlen.le hρ hθ,
    mul_div_cancel_left₀ s hpos.ne'] at h'
  have hd := K.dist_sq ρ ρ (σ s) (σ' s) hρ.le hρ.le
  rw [h', dist_self] at hd
  have h2 : 2 * ρ ^ 2 * (1 - Real.cos (dist (σ s) (σ' s))) = 0 := by linarith
  have hcos : Real.cos (dist (σ s) (σ' s)) = Real.cos 0 := by
    rw [Real.cos_zero]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · linarith
  exact Real.injOn_cos ⟨dist_nonneg, K.dist_le_pi _ _⟩ ⟨le_rfl, hπ.le⟩ hcos

/-- **Theorem `tr:T1` for an `HKSpace` with a sphere** (the setting of the paper):
`φ : M → (-∞,+∞]` lower semicontinuous and strongly geodesically `Λ`-convex with respect to
`HK`, `ν` an `SHK` geodesic along which `φ` is finite and
`D_r φ(ν t) = liminf_{h↓0} (φ((1+h)² ν t) - φ(ν t))/h ≤ Cst`.  Then `φ` restricted to the
probabilities is `(Λ - Cst)`-convex along `ν`. -/
theorem tr_T1_HK {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M}
    (S : H.Sphere P) {φ : M → EReal} {Λ Cst : ℝ}
    (hlsc : LowerSemicontinuous φ) (hbot : NeverBot φ)
    (hconv : StronglyGeodesicallyConvex φ Λ)
    {ν : ℝ → P} (hν : IsGeodesic ν)
    (hfin : ∀ t ∈ Icc (0 : ℝ) 1, S.toM (ν t) ∈ dom φ)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1,
      rightDerivAtOne (fun r : ℝ => φ (H.scale r (S.toM (ν t)))) ≤ (Cst : EReal)) :
    IsLamConvexAlong (fun ν' : P => φ (S.toM ν')) (Λ - Cst) ν := by
  have : Nonempty P := ⟨ν 0⟩
  have h := tr_T1_of_baseDiam S.toMetricCone S.baseDiamLeHalfPi hlsc hbot hconv hν
    (fun t ht => by
      show H.scale 1 (S.toM (ν t)) ∈ dom φ
      rw [H.scale_one]
      exact hfin t ht) hD
  have e : (fun ν' : P => φ (S.toMetricCone.scale 1 ν')) = fun ν' : P => φ (S.toM ν') := by
    funext ν'
    show φ (H.scale 1 (S.toM ν')) = φ (S.toM ν')
    rw [H.scale_one]
  rw [e] at h
  exact h

end EVIPaper.Sec3
