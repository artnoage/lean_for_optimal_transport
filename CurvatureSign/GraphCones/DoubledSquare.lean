module

public import CurvatureSign.GraphCones.DoubledSquareLink
public import CurvatureSign.GraphCones.ApexMinimumJoint
public import CurvatureSign.GraphCones.TwoPageEnergy

/-!
# The doubled square compact complex and its contrasting energies

Formalizes Proposition *The doubled square* (Section `s:link`):
1. The compact triangular complex `doubledSquareComplex = {y | dsBound y ≤ 1}` in
   `PhysicalCone DoubledSquarePoint` (one Euclidean isosceles triangle of apex angle `l = 3π/8`
   and radial side length `1` per link edge) is a compact geodesic metric space containing the
   apex ball of radius `cos(l/2)`.
2. Every everywhere-finite lower semicontinuous weakly geodesically `λ`-convex energy on
   `doubledSquareComplex` satisfies the AGS joint comparison `JointComparisonOn` at `λ` for all
   `τ > 0` with `1 / τ + λ > 0`.
3. There is a proper lower semicontinuous weakly geodesically convex (`λ = 0`) extended-valued
   energy supported on the isometric circle disk `dsCircleDisk ⊆ doubledSquareComplex` that
   admits two distinct exact proximal minimizers at arbitrarily small step sizes `τ > 0`, ruling
   out `JointComparisonOn` at every fixed modulus `ν : ℝ`.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone
open MetricFlows

private theorem eq_apex_or_rayPoint {Γ : Type*} (y : PhysicalCone Γ) :
    y = apex ∨ ∃ (p : Γ) (r : ℝ), 0 < r ∧ y = rayPoint p r := by
  rcases y with ⟨_ | ⟨p, r⟩⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨p, r.1, r.2, ?_⟩
    simp only [rayPoint, unitLift, scale_positive r.2]
    change positive (p, r) = positive (p, ⟨r.1 * 1, _⟩)
    congr 1; apply Prod.ext
    · rfl
    · ext; exact (mul_one _).symm

private theorem radius_rayPoint {Γ : Type*} (p : Γ) {r : ℝ} (hr : 0 ≤ r) :
    radius (rayPoint p r) = r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [rayPoint]
  · simp [rayPoint, unitLift, scale_positive hpos]

private theorem scale_rayPoint {Γ : Type*} (p : Γ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    scale a (rayPoint p r) = rayPoint p (a * r) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [rayPoint]
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [rayPoint]
  simp only [rayPoint, unitLift, scale_positive hr_pos, scale_positive ha_pos,
    scale_positive (mul_pos ha_pos hr_pos)]
  congr 1; ext <;> simp

private theorem dist_rayPoint_same {Γ : Type*} [MetricSpace Γ] (p : Γ) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    dist (rayPoint p r₁) (rayPoint p r₂) = |r₁ - r₂| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_sq_rayPoint p p hr₁ hr₂, dist_self,
    min_eq_right pi_pos.le, cos_zero, sq_abs]
  ring

private theorem dist_scale_scale {Γ : Type*} [MetricSpace Γ] (y : PhysicalCone Γ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (scale a y) (scale b y) = |b - a| * radius y := by
  rcases eq_apex_or_rayPoint y with rfl | ⟨p, r, hr, rfl⟩
  · simp [scale_apex, radius_apex]
  · rw [scale_rayPoint p ha hr.le, scale_rayPoint p hb hr.le, radius_rayPoint p hr.le,
      dist_rayPoint_same p (mul_nonneg ha hr.le) (mul_nonneg hb hr.le),
      show a * r - b * r = -(b - a) * r by ring, abs_mul, abs_neg, abs_of_pos hr]

private theorem polar_re_eq_norm_cos (z : ℂ) : ‖z‖ * cos z.arg = z.re := by
  have h := congrArg Complex.re (eq_polar_arg_norm z)
  exact h.symm

private theorem polar_im_eq_norm_sin (z : ℂ) : ‖z‖ * sin z.arg = z.im := by
  have h := congrArg Complex.im (eq_polar_arg_norm z)
  exact h.symm

/-! ### Section 1: The compact triangular complex `doubledSquareComplex` -/

/-- Unit-sphere profile `cos(θ - l/2) / cos(l/2)` of the isosceles triangle truncation on
`DoubledSquarePoint`. Equal to `1` at every vertex and in `[1, 1 / cos(l/2)]` everywhere. -/
noncomputable def dsProfile : DoubledSquarePoint → ℝ
  | .vertex _ => 1
  | .inside _ _ t => cos (t.1 - dsLength / 2) / cos (dsLength / 2)

theorem cos_half_dsLength_pos : 0 < cos (dsLength / 2) := by
  apply cos_pos_of_mem_Ioo
  unfold dsLength
  exact ⟨by linarith only [pi_pos], by linarith only [pi_pos]⟩

theorem dsProfile_dsSite (k : Fin 4) (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 dsLength) :
    dsProfile (dsSite k b s) = cos (s - dsLength / 2) / cos (dsLength / 2) := by
  rcases hs.1.eq_or_lt with rfl | h₀
  · rw [dsSite_zero, dsProfile, zero_sub, cos_neg, div_self cos_half_dsLength_pos.ne']
  rcases hs.2.eq_or_lt with rfl | h₁
  · rw [dsSite_end, dsProfile, show dsLength - dsLength / 2 = dsLength / 2 by ring,
      div_self cos_half_dsLength_pos.ne']
  · simp [dsSite, h₀.not_ge, h₁.not_ge, dsProfile]

theorem dsProfile_bounds (p : DoubledSquarePoint) :
    1 ≤ dsProfile p ∧ dsProfile p ≤ 1 / cos (dsLength / 2) := by
  have hc := cos_half_dsLength_pos
  have hl := dsLength_pos
  cases p with
  | vertex k =>
    refine ⟨le_rfl, (le_div_iff₀ hc).mpr ?_⟩
    simp only [dsProfile, one_mul]; exact cos_le_one _
  | inside k b t =>
    dsimp only [dsProfile]
    have habs : |t.1 - dsLength / 2| ≤ dsLength / 2 :=
      abs_le.mpr ⟨by linarith only [t.2.1], by linarith only [t.2.2]⟩
    have hcos_ge : cos (dsLength / 2) ≤ cos (t.1 - dsLength / 2) := by
      rw [← cos_abs (t.1 - dsLength / 2)]
      exact antitoneOn_cos ⟨abs_nonneg _, habs.trans (by unfold dsLength; linarith only [pi_pos])⟩
        ⟨by linarith only [hl], by unfold dsLength; linarith only [pi_pos]⟩ habs
    exact ⟨(le_div_iff₀ hc).mpr (by linarith only [hcos_ge]),
      div_le_div_of_nonneg_right (cos_le_one _) hc.le⟩

/-- Near a vertex `k` (within distance `l / 2`), `dsProfile p` depends solely on `dist p (.vertex k)`. -/
theorem dsProfile_near_vertex (k : Fin 4) {p : DoubledSquarePoint}
    (hp : dist p (.vertex k) ≤ dsLength / 2) :
    dsProfile p = cos (dsLength / 2 - dist p (.vertex k)) / cos (dsLength / 2) := by
  have hl := dsLength_pos
  have h4l := four_dsLength_pos
  have hc := cos_half_dsLength_pos
  cases p with
  | vertex k' =>
    have hkk : k' = k := by
      by_contra hne
      have hd : dist (DoubledSquarePoint.vertex k') (.vertex k) ≥ dsLength := by
        change dist (dsFold (.vertex k')) (dsFold (.vertex k)) ≥ dsLength
        have hne_val : k'.val ≠ k.val := fun h ↦ hne (Fin.ext h)
        have hdiff : dist (((k'.val : ℝ) * dsLength : ℝ) : AddCircle (4 * dsLength))
            (((k.val : ℝ) * dsLength : ℝ) : AddCircle (4 * dsLength)) ≥ dsLength := by
          rcases le_total k'.val k.val with hle | hle
          · have hlt : k'.val < k.val := lt_of_le_of_ne hle hne_val
            have h1 : (k'.val : ℝ) * dsLength ≤ (k.val : ℝ) * dsLength := by
              have : (k'.val : ℝ) ≤ k.val := by exact_mod_cast hle
              nlinarith only [this, hl]
            have h2 : (k.val : ℝ) * dsLength - (k'.val : ℝ) * dsLength ≤ 3 * dsLength := by
              have hk'0 : (0 : ℝ) ≤ k'.val := Nat.cast_nonneg _
              have hk3 : (k.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
              nlinarith only [hk'0, hk3, hl]
            have h3 : dsLength ≤ (k.val : ℝ) * dsLength - (k'.val : ℝ) * dsLength := by
              have : (k'.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hlt
              nlinarith only [this, hl]
            rw [TetrahedralCycle.circle_dist_min h4l h1 (by linarith only [h2, hl])]
            exact le_min h3 (by linarith only [h2, hl])
          · rw [dist_comm]
            have hlt : k.val < k'.val := lt_of_le_of_ne hle hne_val.symm
            have h1 : (k.val : ℝ) * dsLength ≤ (k'.val : ℝ) * dsLength := by
              have : (k.val : ℝ) ≤ k'.val := by exact_mod_cast hle
              nlinarith only [this, hl]
            have h2 : (k'.val : ℝ) * dsLength - (k.val : ℝ) * dsLength ≤ 3 * dsLength := by
              have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
              have hk'3 : (k'.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k'.isLt
              nlinarith only [hk0, hk'3, hl]
            have h3 : dsLength ≤ (k'.val : ℝ) * dsLength - (k.val : ℝ) * dsLength := by
              have : (k.val : ℝ) + 1 ≤ k'.val := by exact_mod_cast hlt
              nlinarith only [this, hl]
            rw [TetrahedralCycle.circle_dist_min h4l h1 (by linarith only [h2, hl])]
            exact le_min h3 (by linarith only [h2, hl])
        exact hdiff
      linarith only [hp, hd, hl]
    subst hkk
    rw [dist_self, sub_zero, dsProfile, div_self hc.ne']
  | inside k' b t =>
    -- Compute `dist (dsFold (.inside k' b t)) (dsFold (.vertex k))`
    have hd_eq : dist (DoubledSquarePoint.inside k' b t) (.vertex k) =
        dist (dsFold (.inside k' b t)) (dsFold (.vertex k)) := rfl
    rw [hd_eq] at hp ⊢
    by_cases h1 : k' = k
    · subst h1
      have hdist : dist (dsFold (.inside k' b t)) (dsFold (.vertex k')) = t.1 := by
        have h' : dist (DoubledSquarePoint.inside k' b t) (.vertex k') = t.1 := by
          rw [← dsSite_inside k' b t, ← dsSite_zero k' b,
            dsSite_arclength k' b ⟨t.2.1.le, t.2.2.le⟩ ⟨le_rfl, hl.le⟩,
            sub_zero, abs_of_pos t.2.1]
        exact hd_eq.symm.trans h'
      rw [hdist, dsProfile, ← cos_neg (t.1 - dsLength / 2), neg_sub]
    · by_cases h2 : dsNext k' = k
      · subst h2
        have hdist : dist (dsFold (.inside k' b t)) (dsFold (.vertex (dsNext k'))) = dsLength - t.1 := by
          have h' : dist (DoubledSquarePoint.inside k' b t) (.vertex (dsNext k')) = dsLength - t.1 := by
            rw [← dsSite_inside k' b t, ← dsSite_end k' b,
              dsSite_arclength k' b ⟨t.2.1.le, t.2.2.le⟩ ⟨hl.le, le_rfl⟩,
              abs_of_nonpos (sub_nonpos.mpr t.2.2.le), neg_sub]
          exact hd_eq.symm.trans h'
        rw [hdist, dsProfile]
        congr 1; congr 1; ring
      · exfalso
        have hge : dsLength ≤ dist (dsFold (.inside k' b t)) (dsFold (.vertex k)) := by
          have ht1 := t.2.1; have ht2 := t.2.2
          have hfin : (k.val + 4 - k'.val) % 4 = 2 ∨ (k.val + 4 - k'.val) % 4 = 3 := by
            have hne1 : k'.val ≠ k.val := fun h ↦ h1 (Fin.ext h)
            have hne2 : (k'.val + 1) % 4 ≠ k.val := by
              intro h; apply h2; apply Fin.ext
              change (k'.val + 1) % 4 = k.val; exact h
            omega
          have hshift : ∀ m : ℕ, (2 ≤ m ∧ m ≤ 3) →
              (((k.val : ℝ) * dsLength : ℝ) : AddCircle (4 * dsLength)) =
                (((k'.val : ℝ) * dsLength + (m : ℝ) * dsLength : ℝ) : AddCircle (4 * dsLength)) →
              dsLength ≤ dist (dsFold (.inside k' b t)) (dsFold (.vertex k)) := by
            intro m hm heq
            simp only [dsFold]
            rw [heq, AddCircle.coe_add, AddCircle.coe_add, dist_add_left]
            have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
            have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast hm.2
            rw [TetrahedralCycle.circle_dist_min h4l
              (by nlinarith only [ht2, hm2, hl]) (by nlinarith only [ht1, hm3, hl])]
            exact le_min (by nlinarith only [ht2, hm2, hl]) (by nlinarith only [ht1, hm3, hl])
          rcases hfin with hm2 | hm3
          · refine hshift 2 ⟨le_rfl, by omega⟩ ?_
            have hmod : (k.val : ℤ) - k'.val = 2 ∨ (k.val : ℤ) - k'.val = -2 := by omega
            rcases hmod with h | h
            · congr 1
              have hr : (k.val : ℝ) - k'.val = 2 := by exact_mod_cast h
              have hk : (k.val : ℝ) = k'.val + 2 := by linarith only [hr]
              rw [hk]; push_cast; ring
            · have hk : (k'.val : ℝ) * dsLength + (2 : ℕ) * dsLength = (k.val : ℝ) * dsLength + 4 * dsLength := by
                have hr : (k.val : ℝ) - k'.val = -2 := by exact_mod_cast h
                have hk' : (k'.val : ℝ) = k.val + 2 := by linarith only [hr]
                rw [hk']; push_cast; ring
              rw [hk, AddCircle.coe_add_period]
          · refine hshift 3 ⟨by omega, le_rfl⟩ ?_
            have hmod : (k.val : ℤ) - k'.val = 3 ∨ (k.val : ℤ) - k'.val = -1 := by omega
            rcases hmod with h | h
            · congr 1
              have hr : (k.val : ℝ) - k'.val = 3 := by exact_mod_cast h
              have hk : (k.val : ℝ) = k'.val + 3 := by linarith only [hr]
              rw [hk]; push_cast; ring
            · have hk : (k'.val : ℝ) * dsLength + (3 : ℕ) * dsLength = (k.val : ℝ) * dsLength + 4 * dsLength := by
                have hr : (k.val : ℝ) - k'.val = -1 := by exact_mod_cast h
                have hk' : (k'.val : ℝ) = k.val + 1 := by linarith only [hr]
                rw [hk']; push_cast; ring
              rw [hk, AddCircle.coe_add_period]
        linarith only [hp, hge, hl]

/-- Near an interior edge point `.inside k b t₀`, every point within `min t₀ (l - t₀)` lies on
the same open edge `(k, b)`. -/
theorem ds_near_inside {k : Fin 4} {b : Bool} {t₀ : Ioo (0 : ℝ) dsLength}
    {p : DoubledSquarePoint}
    (hp : dist p (.inside k b t₀) < min t₀.1 (dsLength - t₀.1)) :
    ∃ t : Ioo (0 : ℝ) dsLength, p = .inside k b t ∧ dist p (.inside k b t₀) = |t.1 - t₀.1| := by
  have hl := dsLength_pos
  have h4l := four_dsLength_pos
  have hlt1 : dist p (.inside k b t₀) < t₀.1 := lt_of_lt_of_le hp (min_le_left _ _)
  have hlt2 : dist p (.inside k b t₀) < dsLength - t₀.1 := lt_of_lt_of_le hp (min_le_right _ _)
  cases p with
  | vertex v =>
    exfalso
    have hfold_ge : min t₀.1 (dsLength - t₀.1) ≤ dist (dsFold (.vertex v)) (dsFold (.inside k b t₀)) := by
      have hne_or : v = k ∨ v = dsNext k ∨ (v ≠ k ∧ v ≠ dsNext k) := by tauto
      rcases hne_or with rfl | rfl | ⟨h1, h2⟩
      · have h' : dist (DoubledSquarePoint.vertex v) (.inside v b t₀) = t₀.1 := by
          rw [dist_comm, ← dsSite_inside v b t₀, ← dsSite_zero v b,
            dsSite_arclength v b ⟨t₀.2.1.le, t₀.2.2.le⟩ ⟨le_rfl, hl.le⟩, sub_zero, abs_of_pos t₀.2.1]
        change min t₀.1 (dsLength - t₀.1) ≤ dist (DoubledSquarePoint.vertex v) (.inside v b t₀)
        rw [h']; exact min_le_left _ _
      · have h' : dist (DoubledSquarePoint.vertex (dsNext k)) (.inside k b t₀) = dsLength - t₀.1 := by
          rw [dist_comm, ← dsSite_inside k b t₀, ← dsSite_end k b,
            dsSite_arclength k b ⟨t₀.2.1.le, t₀.2.2.le⟩ ⟨hl.le, le_rfl⟩,
            abs_of_nonpos (sub_nonpos.mpr t₀.2.2.le), neg_sub]
        change min t₀.1 (dsLength - t₀.1) ≤ dist (DoubledSquarePoint.vertex (dsNext k)) (.inside k b t₀)
        rw [h']; exact min_le_right _ _
      · by_contra hlt_min
        push Not at hlt_min
        obtain ⟨x, hx, hfx⟩ := dsExists_outside_shift k (.vertex v) (by intro b' t' heq; cases heq)
        have hd_eq : dist (dsFold (.vertex v)) (dsFold (.inside k b t₀)) =
            min (x - t₀.1) (4 * dsLength - (x - t₀.1)) := by
          rw [dist_comm, hfx, dsFold, AddCircle.coe_add, AddCircle.coe_add, dist_add_left]
          exact TetrahedralCycle.circle_dist_min h4l (by linarith only [t₀.2.2, hx.1])
            (by linarith only [t₀.2.1, hx.2])
        rw [hd_eq] at hlt_min
        have hge : min t₀.1 (dsLength - t₀.1) ≤ min (x - t₀.1) (4 * dsLength - (x - t₀.1)) :=
          le_min ((min_le_right _ _).trans (by linarith only [hx.1]))
            ((min_le_left _ _).trans (by linarith only [hx.2]))
        linarith only [hlt_min, hge]
    exact lt_irrefl _ (lt_of_le_of_lt hfold_ge hp)
  | inside k' b' t =>
    by_cases hk : k' = k
    · subst hk
      by_cases hb : b' = b
      · subst hb
        refine ⟨t, rfl, ?_⟩
        rw [← dsSite_inside k' b' t, ← dsSite_inside k' b' t₀,
          dsSite_arclength k' b' ⟨t.2.1.le, t.2.2.le⟩ ⟨t₀.2.1.le, t₀.2.2.le⟩]
      · exfalso
        rw [dsDist_parallel k' hb] at hp
        have hge : min t₀.1 (dsLength - t₀.1) ≤ min (t.1 + t₀.1) (2 * dsLength - t.1 - t₀.1) :=
          le_min ((min_le_left _ _).trans (by linarith only [t.2.1]))
            ((min_le_right _ _).trans (by linarith only [t.2.2]))
        linarith only [hp, hge]
    · exfalso
      obtain ⟨x, hx, hfx⟩ := dsExists_outside_shift k (.inside k' b' t) (by
        intro b'' t'' heq; cases heq; exact hk rfl)
      have hfold_le := dsFold_nonexpansive (.inside k' b' t) (.inside k b t₀)
      have hd_eq : dist (dsFold (.inside k' b' t)) (dsFold (.inside k b t₀)) =
          min (x - t₀.1) (4 * dsLength - (x - t₀.1)) := by
        rw [dist_comm, dsFold, hfx, AddCircle.coe_add, AddCircle.coe_add, dist_add_left]
        exact TetrahedralCycle.circle_dist_min h4l (by linarith only [t₀.2.2, hx.1])
          (by linarith only [t₀.2.1, hx.2])
      rw [hd_eq] at hfold_le
      have hge : min t₀.1 (dsLength - t₀.1) ≤ min (x - t₀.1) (4 * dsLength - (x - t₀.1)) :=
        le_min ((min_le_right _ _).trans (by linarith only [hx.1]))
          ((min_le_left _ _).trans (by linarith only [hx.2]))
      linarith only [hp, hfold_le, hge]

/-- Continuity of `dsProfile` on `DoubledSquarePoint`. -/
theorem continuous_dsProfile : Continuous dsProfile := by
  rw [Metric.continuous_iff]
  intro p ε hε
  have hc := cos_half_dsLength_pos
  have hl := dsLength_pos
  cases p with
  | vertex k =>
    refine ⟨min (dsLength / 2) (ε * cos (dsLength / 2)),
      lt_min (by linarith only [hl]) (mul_pos hε hc), fun q hq ↦ ?_⟩
    have hq1 : dist q (.vertex k) ≤ dsLength / 2 := (lt_of_lt_of_le hq (min_le_left _ _)).le
    have hq2 : dist q (.vertex k) < ε * cos (dsLength / 2) := lt_of_lt_of_le hq (min_le_right _ _)
    rw [Real.dist_eq, dsProfile_near_vertex k hq1, dsProfile, ← div_self hc.ne', ← sub_div,
      abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    have hcos : |cos (dsLength / 2 - dist q (.vertex k)) - cos (dsLength / 2)| ≤
        |(dsLength / 2 - dist q (.vertex k)) - dsLength / 2| := abs_cos_sub_cos_le _ _
    rw [show dsLength / 2 - dist q (.vertex k) - dsLength / 2 = -dist q (.vertex k) by ring,
      abs_neg, abs_of_nonneg dist_nonneg] at hcos
    exact hcos.trans_lt hq2
  | inside k b t₀ =>
    refine ⟨min (min t₀.1 (dsLength - t₀.1)) (ε * cos (dsLength / 2)),
      lt_min (lt_min t₀.2.1 (sub_pos.mpr t₀.2.2)) (mul_pos hε hc), fun q hq ↦ ?_⟩
    obtain ⟨t, rfl, hdist⟩ := ds_near_inside (lt_of_lt_of_le hq (min_le_left _ _))
    have hq2 : |t.1 - t₀.1| < ε * cos (dsLength / 2) := by
      rw [← hdist]; exact lt_of_lt_of_le hq (min_le_right _ _)
    rw [Real.dist_eq, dsProfile, dsProfile, ← sub_div, abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    have hcos : |cos (t.1 - dsLength / 2) - cos (t₀.1 - dsLength / 2)| ≤
        |(t.1 - dsLength / 2) - (t₀.1 - dsLength / 2)| := abs_cos_sub_cos_le _ _
    rw [show (t.1 - dsLength / 2) - (t₀.1 - dsLength / 2) = t.1 - t₀.1 by ring] at hcos
    exact hcos.trans_lt hq2

/-- Defining function `r * cos(θ - l/2) / cos(l/2)` of the compact triangular complex
`doubledSquareComplex = {y | dsBound y ≤ 1}` in `PhysicalCone DoubledSquarePoint`. -/
noncomputable def dsBound (y : PhysicalCone DoubledSquarePoint) : ℝ :=
  homogeneousExtension dsProfile y

@[simp] theorem dsBound_apex : dsBound apex = 0 := rfl

theorem dsBound_ray (p : DoubledSquarePoint) {r : ℝ} (hr : 0 ≤ r) :
    dsBound (rayPoint p r) = r * dsProfile p :=
  homogeneousExtension_ray dsProfile p hr

theorem dsBound_bounds (y : PhysicalCone DoubledSquarePoint) :
    radius y ≤ dsBound y ∧ dsBound y ≤ radius y / cos (dsLength / 2) := by
  rcases eq_apex_or_rayPoint y with rfl | ⟨p, r, hr, rfl⟩
  · simp [dsBound_apex, radius_apex]
  · rw [dsBound_ray p hr.le, radius_rayPoint p hr.le]
    have hb := dsProfile_bounds p
    exact ⟨by nlinarith only [hr, hb.1], by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hb.2 hr.le⟩

theorem continuous_dsBound : Continuous dsBound := by
  have hc := cos_half_dsLength_pos
  rw [Metric.continuous_iff]
  intro y ε hε
  rcases eq_apex_or_rayPoint y with rfl | ⟨p₀, r₀, hr₀, rfl⟩
  · refine ⟨ε * cos (dsLength / 2), mul_pos hε hc, fun z hz ↦ ?_⟩
    rw [dsBound_apex, Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (radius_nonneg z) (dsBound_bounds z).1)]
    have hz' : radius z < ε * cos (dsLength / 2) := by simpa [dist_apex_right] using hz
    exact (dsBound_bounds z).2.trans_lt ((div_lt_iff₀ hc).mpr hz')
  · -- Away from `apex`, both `radius` and `dsProfile ∘ direction` are continuous!
    have hcont_p := Metric.continuous_iff.mp continuous_dsProfile p₀ (ε / (4 * r₀))
      (div_pos hε (by linarith only [hr₀]))
    obtain ⟨δp, hδp, hprof⟩ := hcont_p
    -- Pick `δ > 0` small enough that `dist z (rayPoint p₀ r₀) < δ` forces `|radius z - r₀|` and `dist p p₀` small!
    set M := 1 / cos (dsLength / 2)
    have hM_pos : 0 < M := one_div_pos.mpr hc
    set δ := min (r₀ / 2) (min (ε / (4 * M)) (r₀ * sin (min (δp / 2) (π / 4)) / 2))
    have hsin_pos : 0 < sin (min (δp / 2) (π / 4)) :=
      sin_pos_of_pos_of_lt_pi (lt_min (by linarith only [hδp]) (by linarith only [pi_pos]))
        ((min_le_right _ _).trans_lt (by linarith only [pi_pos]))
    have hδ_pos : 0 < δ := lt_min (by linarith only [hr₀])
      (lt_min (div_pos hε (by linarith only [hM_pos])) (by positivity))
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    have hδ1 : dist z (rayPoint p₀ r₀) < r₀ / 2 := lt_of_lt_of_le hz (min_le_left _ _)
    have hδ2 : dist z (rayPoint p₀ r₀) < ε / (4 * M) :=
      lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _))
    have hδ3 : dist z (rayPoint p₀ r₀) < r₀ * sin (min (δp / 2) (π / 4)) / 2 :=
      lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_right _ _))
    have hrad_diff : |radius z - r₀| ≤ dist z (rayPoint p₀ r₀) := by
      have h3 := abs_dist_sub_le z (rayPoint p₀ r₀) apex
      rwa [dist_apex_right, dist_apex_right, radius_rayPoint p₀ hr₀.le] at h3
    have hrz_pos : 0 < radius z := by linarith only [(abs_le.mp hrad_diff).1, hδ1, hr₀]
    rcases eq_apex_or_rayPoint z with rfl | ⟨p, r, hr, rfl⟩
    · simp [radius_apex] at hrz_pos
    rw [radius_rayPoint p hr.le] at hrad_diff hrz_pos
    have hdist_p : dist p p₀ < δp := by
      -- Lower bound `dist (rayPoint p r) (rayPoint p₀ r₀) ≥ r₀ * sin (min π (dist p p₀))`
      have hsq := dist_sq_rayPoint p p₀ hr.le hr₀.le
      have hsin_sq : (r₀ * sin (min π (dist p p₀))) ^ 2 ≤ dist (rayPoint p r) (rayPoint p₀ r₀) ^ 2 := by
        rw [hsq]
        have hpy : (r - r₀ * cos (min π (dist p p₀))) ^ 2 + (r₀ * sin (min π (dist p p₀))) ^ 2 =
            r ^ 2 + r₀ ^ 2 - 2 * r * r₀ * cos (min π (dist p p₀)) := by
          have := sin_sq_add_cos_sq (min π (dist p p₀))
          nlinarith only [this]
        nlinarith only [hpy, sq_nonneg (r - r₀ * cos (min π (dist p p₀)))]
      have hsin_nn : 0 ≤ r₀ * sin (min π (dist p p₀)) :=
        mul_nonneg hr₀.le (sin_nonneg_of_nonneg_of_le_pi (le_min pi_pos.le dist_nonneg) (min_le_left _ _))
      have hsin_le : r₀ * sin (min π (dist p p₀)) ≤ dist (rayPoint p r) (rayPoint p₀ r₀) := by
        nlinarith only [hsin_sq, hsin_nn, dist_nonneg (x := rayPoint p r) (y := rayPoint p₀ r₀)]
      -- Wait: if `dist p p₀ ≥ π / 2`, then `cos ≤ 0` so `dist ≥ r₀ > r₀ / 2`, contradicting `hδ1`!
      have hlt_half_pi : dist p p₀ < π / 2 := by
        by_contra hge
        push Not at hge
        have hcos_le : cos (min π (dist p p₀)) ≤ 0 :=
          cos_nonpos_of_pi_div_two_le_of_le (le_min (by linarith only [pi_pos]) hge)
            ((min_le_left _ _).trans (by linarith only [pi_pos]))
        have hsq_ge : r₀ ^ 2 ≤ dist (rayPoint p r) (rayPoint p₀ r₀) ^ 2 := by
          rw [hsq]
          have hnn : 0 ≤ r * r₀ * (-cos (min π (dist p p₀))) :=
            mul_nonneg (mul_nonneg hr.le hr₀.le) (neg_nonneg.mpr hcos_le)
          nlinarith only [hnn, sq_nonneg r]
        have : r₀ ≤ dist (rayPoint p r) (rayPoint p₀ r₀) := by
          nlinarith only [hsq_ge, hr₀, dist_nonneg (x := rayPoint p r) (y := rayPoint p₀ r₀)]
        linarith only [this, hδ1, hr₀]
      have hmin_eq : min π (dist p p₀) = dist p p₀ := min_eq_right (by linarith only [hlt_half_pi, pi_pos])
      rw [hmin_eq] at hsin_le
      have hsin_lt : sin (dist p p₀) < sin (min (δp / 2) (π / 4)) := by
        nlinarith only [hsin_le, hδ3, hr₀, hsin_pos]
      have hlt_min : dist p p₀ < min (δp / 2) (π / 4) := by
        by_contra hge
        push Not at hge
        have := strictMonoOn_sin.monotoneOn
          ⟨by linarith only [le_min (by linarith only [hδp] : 0 ≤ δp / 2) (by linarith only [pi_pos] : 0 ≤ π / 4), pi_pos],
            (min_le_right _ _).trans (by linarith only [pi_pos])⟩
          ⟨by linarith only [dist_nonneg (x := p) (y := p₀), pi_pos], hlt_half_pi.le⟩ hge
        linarith only [this, hsin_lt]
      exact hlt_min.trans_le ((min_le_left _ _).trans (by linarith only [hδp]))
    have hprof_lt : |dsProfile p - dsProfile p₀| < ε / (4 * r₀) := by
      simpa only [Real.dist_eq] using hprof p hdist_p
    rw [Real.dist_eq, dsBound_ray p hr.le, dsBound_ray p₀ hr₀.le]
    have hsplit : r * dsProfile p - r₀ * dsProfile p₀ =
        (r - r₀) * dsProfile p + r₀ * (dsProfile p - dsProfile p₀) := by ring
    rw [hsplit]
    have h1 : |(r - r₀) * dsProfile p| < ε / 4 := by
      rw [abs_mul, abs_of_nonneg (le_trans zero_le_one (dsProfile_bounds p).1)]
      have hdp : dsProfile p ≤ M := (dsProfile_bounds p).2
      have hlt : |r - r₀| < ε / (4 * M) := hrad_diff.trans_lt hδ2
      calc |r - r₀| * dsProfile p ≤ |r - r₀| * M := mul_le_mul_of_nonneg_left hdp (abs_nonneg _)
        _ < (ε / (4 * M)) * M := mul_lt_mul_of_pos_right hlt hM_pos
        _ = ε / 4 := by field_simp [hM_pos.ne']
    have h2 : |r₀ * (dsProfile p - dsProfile p₀)| < ε / 4 := by
      rw [abs_mul, abs_of_pos hr₀]
      calc r₀ * |dsProfile p - dsProfile p₀| < r₀ * (ε / (4 * r₀)) :=
            mul_lt_mul_of_pos_left hprof_lt hr₀
        _ = ε / 4 := by field_simp [hr₀.ne']
    exact (abs_add_le _ _).trans_lt (by linarith only [h1, h2, hε])

/-- The compact triangular complex over the doubled square (`graph-links.tex:190`). -/
def doubledSquareComplex : Set (PhysicalCone DoubledSquarePoint) :=
  {y | dsBound y ≤ 1}

theorem apex_mem_doubledSquareComplex : apex ∈ doubledSquareComplex := by
  simp [doubledSquareComplex, dsBound_apex]

theorem closedBall_subset_doubledSquareComplex :
    Metric.closedBall (apex : PhysicalCone DoubledSquarePoint) (cos (dsLength / 2)) ⊆
      doubledSquareComplex := by
  intro y hy
  have hrad : radius y ≤ cos (dsLength / 2) := by simpa [Metric.mem_closedBall, dist_apex_right] using hy
  have h2 := (dsBound_bounds y).2
  exact h2.trans ((div_le_one cos_half_dsLength_pos).mpr hrad)

theorem doubledSquareComplex_subset_closedBall :
    doubledSquareComplex ⊆ Metric.closedBall (apex : PhysicalCone DoubledSquarePoint) 1 := by
  intro y hy
  simpa [Metric.mem_closedBall, dist_apex_right] using (dsBound_bounds y).1.trans hy

theorem isClosed_doubledSquareComplex : IsClosed doubledSquareComplex :=
  isClosed_le continuous_dsBound continuous_const

theorem isCompact_doubledSquareComplex : IsCompact doubledSquareComplex := by
  have : CompactSpace DoubledSquarePoint := ⟨doubledSquareLink.isCompact_univ⟩
  let φ : DoubledSquarePoint × Icc (0 : ℝ) 1 → PhysicalCone DoubledSquarePoint :=
    fun pr ↦ rayPoint pr.1 pr.2.1
  have hcont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro ⟨p₀, r₀⟩ ε hε
    refine ⟨min (ε / 2) (ε / (2 * (r₀.1 + 1))),
      lt_min (by linarith only [hε]) (div_pos hε (by linarith only [r₀.2.1])), fun ⟨p, r⟩ hpr ↦ ?_⟩
    have hdp : dist p p₀ < ε / (2 * (r₀.1 + 1)) :=
      (le_max_left (dist p p₀) (dist r r₀)).trans_lt (lt_of_lt_of_le hpr (min_le_right _ _))
    have hdr : |r.1 - r₀.1| < ε / 2 := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using
        (le_max_right (dist p p₀) (dist r r₀)).trans_lt (lt_of_lt_of_le hpr (min_le_left _ _))
    -- Triangle inequality via `rayPoint p r₀`
    have h1 : dist (rayPoint p r.1) (rayPoint p r₀.1) ≤ |r.1 - r₀.1| := by
      rw [dist_rayPoint_same p r.2.1 r₀.2.1]
    have h2 : dist (rayPoint p r₀.1) (rayPoint p₀ r₀.1) ≤ r₀.1 * dist p p₀ := by
      have hsq := dist_sq_rayPoint p p₀ r₀.2.1 r₀.2.1
      have h1m : 1 - cos (min π (dist p p₀)) ≤ (min π (dist p p₀)) ^ 2 / 2 := by
        have := Real.one_sub_sq_div_two_le_cos (x := min π (dist p p₀))
        linarith only [this]
      have hmin_le : min π (dist p p₀) ≤ dist p p₀ := min_le_right _ _
      have hmin_nn : 0 ≤ min π (dist p p₀) := le_min pi_pos.le dist_nonneg
      have hsq_le : dist (rayPoint p r₀.1) (rayPoint p₀ r₀.1) ^ 2 ≤ (r₀.1 * dist p p₀) ^ 2 := by
        rw [hsq]
        have hmin_sq : (min π (dist p p₀)) ^ 2 ≤ dist p p₀ ^ 2 :=
          (sq_le_sq₀ hmin_nn dist_nonneg).mpr hmin_le
        nlinarith only [h1m, hmin_sq, sq_nonneg r₀.1]
      exact (sq_le_sq₀ dist_nonneg (mul_nonneg r₀.2.1 dist_nonneg)).mp hsq_le
    have h2_lt : r₀.1 * dist p p₀ < ε / 2 := by
      have hden : 0 < r₀.1 + 1 := by linarith only [r₀.2.1]
      have hlt' : (r₀.1 + 1) * dist p p₀ < ε / 2 := by
        have := (lt_div_iff₀ (show 0 < 2 * (r₀.1 + 1) by linarith only [hden])).mp hdp
        linarith only [this]
      nlinarith only [hlt', dist_nonneg (x := p) (y := p₀)]
    calc dist (φ (p, r)) (φ (p₀, r₀))
        ≤ dist (rayPoint p r.1) (rayPoint p r₀.1) + dist (rayPoint p r₀.1) (rayPoint p₀ r₀.1) :=
          dist_triangle _ _ _
      _ ≤ |r.1 - r₀.1| + r₀.1 * dist p p₀ := add_le_add h1 h2
      _ < ε := by linarith only [hdr, h2_lt]
  have hsub : doubledSquareComplex ⊆ φ '' univ := by
    intro y hy
    have hrad : radius y ≤ 1 := (dsBound_bounds y).1.trans hy
    rcases eq_apex_or_rayPoint y with rfl | ⟨p, r, hr, rfl⟩
    · exact ⟨(.vertex 0, ⟨0, le_rfl, zero_le_one⟩), mem_univ _, by simp [φ, rayPoint]⟩
    · rw [radius_rayPoint p hr.le] at hrad
      exact ⟨(p, ⟨r, hr.le, hrad⟩), mem_univ _, rfl⟩
  exact (isCompact_univ.image hcont).of_isClosed_subset isClosed_doubledSquareComplex hsub

noncomputable instance : CompactSpace doubledSquareComplex :=
  isCompact_iff_compactSpace.mp isCompact_doubledSquareComplex

/-! ### Section 2: Convexity of `dsBound` along local-isometry sector chords -/

/-- Any local isometry from an interval `I ⊆ ℝ` to `ℝ` is affine with slope `± 1`. -/
private theorem real_isometry_on_interval {I : Set ℝ} {u₀ : ℝ} (hu₀ : u₀ ∈ I)
    {τ : ℝ → ℝ} (hiso : ∀ u₁ ∈ I, ∀ u₂ ∈ I, |τ u₁ - τ u₂| = |u₁ - u₂|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ u ∈ I, τ u = τ u₀ + σ * (u - u₀) := by
  by_cases hsub : ∃ u₁ ∈ I, u₁ ≠ u₀
  · obtain ⟨u₁, hu₁, hne⟩ := hsub
    have h1 := hiso u₁ hu₁ u₀ hu₀
    have hsq1 : (τ u₁ - τ u₀) ^ 2 = (u₁ - u₀) ^ 2 := by
      rw [← sq_abs (τ u₁ - τ u₀), ← sq_abs (u₁ - u₀), h1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with hpos | hneg
    · refine ⟨1, Or.inl rfl, fun u hu ↦ ?_⟩
      have hsq_u : (τ u - τ u₀) ^ 2 = (u - u₀) ^ 2 := by
        rw [← sq_abs (τ u - τ u₀), ← sq_abs (u - u₀), hiso u hu u₀ hu₀]
      have hsq_u1 : (τ u - τ u₁) ^ 2 = (u - u₁) ^ 2 := by
        rw [← sq_abs (τ u - τ u₁), ← sq_abs (u - u₁), hiso u hu u₁ hu₁]
      have hlin : (τ u - τ u₀) * (u₁ - u₀) = (u - u₀) * (u₁ - u₀) := by
        have : τ u - τ u₁ = (τ u - τ u₀) - (u₁ - u₀) := by linarith only [hpos]
        rw [this] at hsq_u1
        have : u - u₁ = (u - u₀) - (u₁ - u₀) := by ring
        rw [this] at hsq_u1
        nlinarith only [hsq_u, hsq_u1]
      have := mul_right_cancel₀ (sub_ne_zero.mpr hne) hlin
      linarith only [this]
    · refine ⟨-1, Or.inr rfl, fun u hu ↦ ?_⟩
      have hsq_u : (τ u - τ u₀) ^ 2 = (u - u₀) ^ 2 := by
        rw [← sq_abs (τ u - τ u₀), ← sq_abs (u - u₀), hiso u hu u₀ hu₀]
      have hsq_u1 : (τ u - τ u₁) ^ 2 = (u - u₁) ^ 2 := by
        rw [← sq_abs (τ u - τ u₁), ← sq_abs (u - u₁), hiso u hu u₁ hu₁]
      have hlin : (τ u - τ u₀) * (u₁ - u₀) = -(u - u₀) * (u₁ - u₀) := by
        have : τ u - τ u₁ = (τ u - τ u₀) + (u₁ - u₀) := by linarith only [hneg]
        rw [this] at hsq_u1
        have : u - u₁ = (u - u₀) - (u₁ - u₀) := by ring
        rw [this] at hsq_u1
        nlinarith only [hsq_u, hsq_u1]
      have := mul_right_cancel₀ (sub_ne_zero.mpr hne) hlin
      linarith only [this]
  · push Not at hsub
    refine ⟨1, Or.inl rfl, fun u hu ↦ ?_⟩
    rw [hsub u hu]; ring

/-- Polar-to-Cartesian linear identity: `‖z‖ * cos (α - z.arg) = z.re * cos α + z.im * sin α`
and `‖z‖ * cos (α + z.arg) = z.re * cos α - z.im * sin α`. -/
private theorem norm_mul_cos_sub_arg (z : ℂ) (α : ℝ) :
    ‖z‖ * cos (α - z.arg) = z.re * cos α + z.im * sin α := by
  have hre := polar_re_eq_norm_cos z
  have him := polar_im_eq_norm_sin z
  rw [cos_sub, mul_add]
  have h1 : ‖z‖ * (cos α * cos z.arg) = z.re * cos α := by rw [← hre]; ring
  have h2 : ‖z‖ * (sin α * sin z.arg) = z.im * sin α := by rw [← him]; ring
  linarith only [h1, h2]

private theorem norm_mul_cos_add_arg (z : ℂ) (α : ℝ) :
    ‖z‖ * cos (α + z.arg) = z.re * cos α - z.im * sin α := by
  have hre := polar_re_eq_norm_cos z
  have him := polar_im_eq_norm_sin z
  rw [cos_add, mul_sub]
  have h1 : ‖z‖ * (cos α * cos z.arg) = z.re * cos α := by rw [← hre]; ring
  have h2 : ‖z‖ * (sin α * sin z.arg) = z.im * sin α := by rw [← him]; ring
  linarith only [h1, h2]

/-- **Convexity of the triangle-truncation function `dsBound` along every positive-radius
local-isometry sector chord.** -/
theorem dsBound_convex_on_localIsometry_sector
    {θ_x θ_w r_x r_w : ℝ} (_hθx : 0 ≤ θ_x) (_hθw : 0 ≤ θ_w)
    (hpos : 0 < θ_x + θ_w) (hlt : θ_x + θ_w < π) (hrx : 0 < r_x) (hrw : 0 < r_w)
    {ρ : ℝ → DoubledSquarePoint}
    (hloc : ∀ u ∈ Icc (-θ_x) θ_w, ∃ ε > 0,
      ∀ u₁ ∈ Icc (-θ_x) θ_w ∩ Ioo (u - ε) (u + ε),
        ∀ u₂ ∈ Icc (-θ_x) θ_w ∩ Ioo (u - ε) (u + ε), dist (ρ u₁) (ρ u₂) = |u₁ - u₂|) :
    let z : ℝ → ℂ := fun t ↦ (1 - t) • polar 0 r_x + t • polar (θ_x + θ_w) r_w
    ConvexOn ℝ (Icc 0 1) (fun t ↦ dsBound (rayPoint (ρ (-θ_x + (z t).arg)) ‖z t‖)) := by
  intro z
  have hc := cos_half_dsLength_pos
  have hl := dsLength_pos
  have hθ_mem : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖z t‖ ∧ (z t).arg ∈ Icc 0 (θ_x + θ_w) := by
    intro t ht
    have hnorm : 0 < ‖z t‖ := by
      have hsq : ‖z t‖ ^ 2 = (1 - t) ^ 2 * r_x ^ 2 + t ^ 2 * r_w ^ 2 +
          2 * (1 - t) * t * r_x * r_w * cos (θ_x + θ_w) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [z, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, polar, cos_zero, sin_zero,
          mul_one, mul_zero, zero_mul, sub_zero, add_zero]
        have hsc := sin_sq_add_cos_sq (θ_x + θ_w)
        calc ((1 - t) * r_x + t * (r_w * cos (θ_x + θ_w))) * ((1 - t) * r_x + t * (r_w * cos (θ_x + θ_w))) +
              (0 + t * (r_w * sin (θ_x + θ_w))) * (0 + t * (r_w * sin (θ_x + θ_w)))
            = (1 - t) ^ 2 * r_x ^ 2 + t ^ 2 * r_w ^ 2 * (sin (θ_x + θ_w) ^ 2 + cos (θ_x + θ_w) ^ 2) +
              2 * (1 - t) * t * r_x * r_w * cos (θ_x + θ_w) := by ring
          _ = (1 - t) ^ 2 * r_x ^ 2 + t ^ 2 * r_w ^ 2 +
              2 * (1 - t) * t * r_x * r_w * cos (θ_x + θ_w) := by rw [hsc, mul_one]
      have hcos_gt : -1 < cos (θ_x + θ_w) := by
        have := strictAntiOn_cos ⟨hpos.le, hlt.le⟩ ⟨pi_pos.le, le_rfl⟩ hlt
        rwa [cos_pi] at this
      have hpos_sq : 0 < ‖z t‖ ^ 2 := by
        rw [hsq]
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · nlinarith only [hrx]
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · nlinarith only [hrw]
        have hprod : 0 < 2 * (1 - t) * t * r_x * r_w := by
          have : 0 < 1 - t := sub_pos.mpr ht1
          positivity
        have hgt : -2 * (1 - t) * t * r_x * r_w < 2 * (1 - t) * t * r_x * r_w * cos (θ_x + θ_w) := by
          nlinarith only [hprod, hcos_gt]
        nlinarith only [hgt, sq_nonneg ((1 - t) * r_x - t * r_w)]
      exact norm_pos_iff.mpr (by intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hpos_sq; exact lt_irrefl 0 hpos_sq)
    have hmem_sec : z t ∈ closedSector (θ_x + θ_w) := by
      have h0 : polar 0 r_x ∈ closedSector (θ_x + θ_w) := by
        rw [closedSector, mem_ofPred_eq]
        have hs := sin_pos_of_pos_of_lt_pi hpos hlt
        simp only [polar, cos_zero, sin_zero, mul_one, mul_zero]
        exact ⟨le_rfl, by nlinarith only [hrx, hs]⟩
      have h1 : polar (θ_x + θ_w) r_w ∈ closedSector (θ_x + θ_w) := by
        rw [closedSector, mem_ofPred_eq]
        have hs := sin_pos_of_pos_of_lt_pi hpos hlt
        simp only [polar]
        exact ⟨by nlinarith only [hrw, hs], by nlinarith only [hrw]⟩
      exact (convex_closedSector (θ_x + θ_w)) h0 h1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact ⟨hnorm, arg_mem_of_mem_closedSector hpos hmem_sec⟩
  have hcont_z : Continuous z := by
    unfold z; fun_prop
  have hcont_arg : ContinuousOn (fun t ↦ (z t).arg) (Icc 0 1) := by
    intro t ht
    have hnot_neg : (z t) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases him : (z t).im = 0
      · left
        have harg := (hθ_mem t ht).2
        have hsin_eq : ‖z t‖ * sin (z t).arg = 0 := by
          rw [polar_im_eq_norm_sin, him]
        have hsin0 : sin (z t).arg = 0 := (mul_eq_zero.mp hsin_eq).resolve_left (hθ_mem t ht).1.ne'
        have harg0 : (z t).arg = 0 := by
          by_contra hne0
          have hpos_arg : 0 < (z t).arg := lt_of_le_of_ne harg.1 (Ne.symm hne0)
          exact (sin_pos_of_pos_of_lt_pi hpos_arg (harg.2.trans_lt hlt)).ne' hsin0
        have hre : (z t).re = ‖z t‖ * cos (z t).arg := (polar_re_eq_norm_cos _).symm
        rw [hre, harg0, cos_zero, mul_one]; exact (hθ_mem t ht).1
      · exact Or.inr him
    exact (Complex.continuousAt_arg hnot_neg).comp_continuousWithinAt hcont_z.continuousWithinAt
  apply convexOn_of_locally_convexOn
  intro t₀ ht₀
  set u₀ := -θ_x + (z t₀).arg
  have hu₀_mem : u₀ ∈ Icc (-θ_x) θ_w :=
    ⟨by linarith only [(hθ_mem t₀ ht₀).2.1], by linarith only [(hθ_mem t₀ ht₀).2.2]⟩
  obtain ⟨ε₀, hε₀, hiso₀⟩ := hloc u₀ hu₀_mem
  have h_eval : ∀ t ∈ Icc (0 : ℝ) 1,
      dsBound (rayPoint (ρ (-θ_x + (z t).arg)) ‖z t‖) = ‖z t‖ * dsProfile (ρ (-θ_x + (z t).arg)) :=
    fun t _ ↦ dsBound_ray _ (norm_nonneg _)
  -- Helper: any affine function `t ↦ c₁ * (z t).re + c₂ * (z t).im` is convex on any convex set
  have h_aff_convex : ∀ (c₁ c₂ : ℝ) (S : Set ℝ), Convex ℝ S →
      ConvexOn ℝ S (fun t ↦ c₁ * (z t).re + c₂ * (z t).im) := by
    intro c₁ c₂ S hS
    refine ⟨hS, fun t₁ _ t₂ _ a b _ _ hab ↦ ?_⟩
    have hz_comb : z (a * t₁ + b * t₂) = a • z t₁ + b • z t₂ := by
      have ha1 : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by
        calc 1 - (a * t₁ + b * t₂) = (a + b) - (a * t₁ + b * t₂) := by rw [hab]
          _ = a * (1 - t₁) + b * (1 - t₂) := by ring
      apply Complex.ext <;>
        (simp only [z, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero];
         rw [ha1]; ring)
    change c₁ * (z (a * t₁ + b * t₂)).re + c₂ * (z (a * t₁ + b * t₂)).im ≤
      a * (c₁ * (z t₁).re + c₂ * (z t₁).im) + b * (c₁ * (z t₂).re + c₂ * (z t₂).im)
    rw [hz_comb]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linarith
  cases hp₀ : ρ u₀ with
  | vertex k =>
    set ε := min ε₀ (dsLength / 2)
    have hε : 0 < ε := lt_min hε₀ (by linarith only [hl])
    obtain ⟨δ, hδ, hδ_arg⟩ := Metric.continuousWithinAt_iff.mp (hcont_arg t₀ ht₀) ε hε
    refine ⟨δ, hδ, ?_⟩
    have hconv_S : Convex ℝ (Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ)) :=
      (convex_Icc 0 1).inter (convex_Ioo _ _)
    -- On `S`, `dsBound (γ t) = max (f₁ t) (f₂ t)` where both `f₁, f₂` are linear in `(z t).re, (z t).im`!
    set α₁ := dsLength / 2 + (z t₀).arg
    set α₂ := dsLength / 2 - (z t₀).arg
    have hf_eq : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ),
        dsBound (rayPoint (ρ (-θ_x + (z t).arg)) ‖z t‖) =
          max ((cos α₁ / cos (dsLength / 2)) * (z t).re + (sin α₁ / cos (dsLength / 2)) * (z t).im)
            ((cos α₂ / cos (dsLength / 2)) * (z t).re + (-sin α₂ / cos (dsLength / 2)) * (z t).im) := by
      intro t ht
      have hu_mem : -θ_x + (z t).arg ∈ Icc (-θ_x) θ_w :=
        ⟨by linarith only [(hθ_mem t ht.1).2.1], by linarith only [(hθ_mem t ht.1).2.2]⟩
      have harg_close : |(z t).arg - (z t₀).arg| < ε := by
        have hdt : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [ht.2.1], by linarith only [ht.2.2]⟩
        simpa only [Real.dist_eq] using hδ_arg ht.1 hdt
      have hu_close : -θ_x + (z t).arg ∈ Ioo (u₀ - ε₀) (u₀ + ε₀) := by
        have h1 := lt_of_lt_of_le harg_close (min_le_left _ _)
        exact ⟨by linarith only [(abs_lt.mp h1).1], by linarith only [(abs_lt.mp h1).2]⟩
      have hu₀_in : u₀ ∈ Icc (-θ_x) θ_w ∩ Ioo (u₀ - ε₀) (u₀ + ε₀) :=
        ⟨hu₀_mem, by linarith only [hε₀], by linarith only [hε₀]⟩
      have hdist_v : dist (ρ (-θ_x + (z t).arg)) (.vertex k) = |(z t).arg - (z t₀).arg| := by
        rw [← hp₀, hiso₀ _ ⟨hu_mem, hu_close⟩ _ hu₀_in]
        congr 1; ring
      have hle_half : dist (ρ (-θ_x + (z t).arg)) (.vertex k) ≤ dsLength / 2 := by
        rw [hdist_v]; exact (lt_of_lt_of_le harg_close (min_le_right _ _)).le
      rw [h_eval t ht.1, dsProfile_near_vertex k hle_half, hdist_v]
      set Δ := (z t).arg - (z t₀).arg
      have hΔ_le : |Δ| ≤ dsLength / 2 := (lt_of_lt_of_le harg_close (min_le_right _ _)).le
      have hcos_max : cos (dsLength / 2 - |Δ|) = max (cos (dsLength / 2 - Δ)) (cos (dsLength / 2 + Δ)) := by
        have hanti : cos (dsLength / 2 + |Δ|) ≤ cos (dsLength / 2 - |Δ|) :=
          antitoneOn_cos
            ⟨by linarith only [hΔ_le], by unfold dsLength at *; linarith only [abs_nonneg Δ, pi_pos]⟩
            ⟨by linarith only [abs_nonneg Δ, hl], by unfold dsLength at *; linarith only [hΔ_le, pi_pos]⟩
            (by linarith only [abs_nonneg Δ])
        rcases le_total 0 Δ with hΔ | hΔ
        · rw [abs_of_nonneg hΔ] at hanti ⊢
          exact (max_eq_left hanti).symm
        · rw [abs_of_nonpos hΔ, sub_neg_eq_add] at hanti ⊢
          rw [show dsLength / 2 + -Δ = dsLength / 2 - Δ by ring] at hanti
          exact (max_eq_right hanti).symm
      have hmul_div : ‖z t‖ * (cos (dsLength / 2 - |Δ|) / cos (dsLength / 2)) =
          (‖z t‖ / cos (dsLength / 2)) * max (cos (dsLength / 2 - Δ)) (cos (dsLength / 2 + Δ)) := by
        rw [hcos_max]; ring
      rw [hmul_div, mul_max_of_nonneg _ _ (div_nonneg (norm_nonneg _) hc.le)]
      have h1 : ‖z t‖ / cos (dsLength / 2) * cos (dsLength / 2 - Δ) =
          (cos α₁ / cos (dsLength / 2)) * (z t).re + (sin α₁ / cos (dsLength / 2)) * (z t).im := by
        have hangle : dsLength / 2 - Δ = α₁ - (z t).arg := by simp only [Δ, α₁]; ring
        rw [hangle, div_mul_eq_mul_div, norm_mul_cos_sub_arg]; ring
      have h2 : ‖z t‖ / cos (dsLength / 2) * cos (dsLength / 2 + Δ) =
          (cos α₂ / cos (dsLength / 2)) * (z t).re + (-sin α₂ / cos (dsLength / 2)) * (z t).im := by
        have hangle : dsLength / 2 + Δ = α₂ + (z t).arg := by simp only [Δ, α₂]; ring
        rw [hangle, div_mul_eq_mul_div, norm_mul_cos_add_arg]; ring
      rw [h1, h2]
    have hmax_conv : ConvexOn ℝ (Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ))
        (fun t ↦ max ((cos α₁ / cos (dsLength / 2)) * (z t).re + (sin α₁ / cos (dsLength / 2)) * (z t).im)
          ((cos α₂ / cos (dsLength / 2)) * (z t).re + (-sin α₂ / cos (dsLength / 2)) * (z t).im)) :=
      (h_aff_convex _ _ _ hconv_S).sup (h_aff_convex _ _ _ hconv_S)
    exact ⟨hconv_S, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
      dsimp only
      rw [hf_eq _ (hconv_S ht₁ ht₂ ha hb hab), hf_eq _ ht₁, hf_eq _ ht₂]
      exact hmax_conv.2 ht₁ ht₂ ha hb hab⟩
  | inside k b s₀ =>
    set ε := min ε₀ (min s₀.1 (dsLength - s₀.1))
    have hε : 0 < ε := lt_min hε₀ (lt_min s₀.2.1 (sub_pos.mpr s₀.2.2))
    obtain ⟨δ, hδ, hδ_arg⟩ := Metric.continuousWithinAt_iff.mp (hcont_arg t₀ ht₀) ε hε
    refine ⟨δ, hδ, ?_⟩
    set I_u := Icc (-θ_x) θ_w ∩ Ioo (u₀ - ε) (u₀ + ε)
    have hu₀_I : u₀ ∈ I_u := ⟨hu₀_mem, by linarith only [hε], by linarith only [hε]⟩
    have hε_le : ε ≤ ε₀ := min_le_left _ _
    have h_on_edge : ∀ u ∈ I_u, ∃ t : Ioo (0 : ℝ) dsLength,
        ρ u = .inside k b t ∧ dist (ρ u) (.inside k b s₀) = |t.1 - s₀.1| := by
      intro u hu
      have hdist_lt : dist (ρ u) (.inside k b s₀) < min s₀.1 (dsLength - s₀.1) := by
        rw [← hp₀, hiso₀ u ⟨hu.1, by linarith only [hu.2.1, hε_le], by linarith only [hu.2.2, hε_le]⟩
          u₀ ⟨hu₀_mem, by linarith only [hε₀], by linarith only [hε₀]⟩]
        exact (abs_lt.mpr ⟨by linarith only [hu.2.1], by linarith only [hu.2.2]⟩).trans_le (min_le_right _ _)
      exact ds_near_inside hdist_lt
    -- Extract the real coordinate `τ u` on `I_u`
    let τ : ℝ → ℝ := fun u ↦
      if h : u ∈ I_u then (Classical.choose (h_on_edge u h)).1 else s₀.1
    have hτ_spec : ∀ u (hu : u ∈ I_u),
        ∃ t : Ioo (0 : ℝ) dsLength, ρ u = .inside k b t ∧ t.1 = τ u := by
      intro u hu
      refine ⟨Classical.choose (h_on_edge u hu), (Classical.choose_spec (h_on_edge u hu)).1, ?_⟩
      simp [τ, hu]
    have hτ_u₀ : τ u₀ = s₀.1 := by
      obtain ⟨t, ht_eq, ht_val⟩ := hτ_spec u₀ hu₀_I
      rw [hp₀, DoubledSquarePoint.inside.injEq] at ht_eq
      rw [← ht_val, ht_eq.2.2]
    have hτ_iso : ∀ u₁ ∈ I_u, ∀ u₂ ∈ I_u, |τ u₁ - τ u₂| = |u₁ - u₂| := by
      intro u₁ hu₁ u₂ hu₂
      obtain ⟨t₁, ht₁, hv₁⟩ := hτ_spec u₁ hu₁
      obtain ⟨t₂, ht₂, hv₂⟩ := hτ_spec u₂ hu₂
      have hd1 : dist (ρ u₁) (ρ u₂) = |u₁ - u₂| :=
        hiso₀ u₁ ⟨hu₁.1, by linarith only [hu₁.2.1, hε_le], by linarith only [hu₁.2.2, hε_le]⟩
          u₂ ⟨hu₂.1, by linarith only [hu₂.2.1, hε_le], by linarith only [hu₂.2.2, hε_le]⟩
      rw [ht₁, ht₂, ← dsSite_inside k b t₁, ← dsSite_inside k b t₂,
        dsSite_arclength k b ⟨t₁.2.1.le, t₁.2.2.le⟩ ⟨t₂.2.1.le, t₂.2.2.le⟩, hv₁, hv₂] at hd1
      exact hd1
    obtain ⟨σ, hσ, hτ_aff⟩ := real_isometry_on_interval hu₀_I hτ_iso
    have hconv_S : Convex ℝ (Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ)) :=
      (convex_Icc 0 1).inter (convex_Ioo _ _)
    -- On `S`, `dsBound (γ t)` is linear in `(z t).re, (z t).im`!
    rcases hσ with rfl | rfl
    · set α := s₀.1 - dsLength / 2 - (z t₀).arg
      have hf_eq : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ),
          dsBound (rayPoint (ρ (-θ_x + (z t).arg)) ‖z t‖) =
            (cos α / cos (dsLength / 2)) * (z t).re + (-sin α / cos (dsLength / 2)) * (z t).im := by
        intro t ht
        have harg_close : |(z t).arg - (z t₀).arg| < ε := by
          have hdt : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [ht.2.1], by linarith only [ht.2.2]⟩
          simpa only [Real.dist_eq] using hδ_arg ht.1 hdt
        have hu_I : -θ_x + (z t).arg ∈ I_u :=
          ⟨⟨by linarith only [(hθ_mem t ht.1).2.1], by linarith only [(hθ_mem t ht.1).2.2]⟩,
            by linarith only [(abs_lt.mp harg_close).1], by linarith only [(abs_lt.mp harg_close).2]⟩
        obtain ⟨t_pt, ht_eq, ht_val⟩ := hτ_spec _ hu_I
        rw [h_eval t ht.1, ht_eq, dsProfile, ht_val, hτ_aff _ hu_I, hτ_u₀]
        have hangle : s₀.1 + 1 * (-θ_x + (z t).arg - u₀) - dsLength / 2 = α + (z t).arg := by
          simp only [u₀, α]; ring
        rw [hangle, mul_div_assoc', div_mul_eq_mul_div, norm_mul_cos_add_arg]; ring
      exact ⟨hconv_S, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
        dsimp only
        rw [hf_eq _ (hconv_S ht₁ ht₂ ha hb hab), hf_eq _ ht₁, hf_eq _ ht₂]
        exact (h_aff_convex _ _ _ hconv_S).2 ht₁ ht₂ ha hb hab⟩
    · set α := s₀.1 - dsLength / 2 + (z t₀).arg
      have hf_eq : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ),
          dsBound (rayPoint (ρ (-θ_x + (z t).arg)) ‖z t‖) =
            (cos α / cos (dsLength / 2)) * (z t).re + (sin α / cos (dsLength / 2)) * (z t).im := by
        intro t ht
        have harg_close : |(z t).arg - (z t₀).arg| < ε := by
          have hdt : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [ht.2.1], by linarith only [ht.2.2]⟩
          simpa only [Real.dist_eq] using hδ_arg ht.1 hdt
        have hu_I : -θ_x + (z t).arg ∈ I_u :=
          ⟨⟨by linarith only [(hθ_mem t ht.1).2.1], by linarith only [(hθ_mem t ht.1).2.2]⟩,
            by linarith only [(abs_lt.mp harg_close).1], by linarith only [(abs_lt.mp harg_close).2]⟩
        obtain ⟨t_pt, ht_eq, ht_val⟩ := hτ_spec _ hu_I
        rw [h_eval t ht.1, ht_eq, dsProfile, ht_val, hτ_aff _ hu_I, hτ_u₀]
        have hangle : s₀.1 + -1 * (-θ_x + (z t).arg - u₀) - dsLength / 2 = α - (z t).arg := by
          simp only [u₀, α]; ring
        rw [hangle, mul_div_assoc', div_mul_eq_mul_div, norm_mul_cos_sub_arg]; ring
      exact ⟨hconv_S, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
        dsimp only
        rw [hf_eq _ (hconv_S ht₁ ht₂ ha hb hab), hf_eq _ ht₁, hf_eq _ ht₂]
        exact (h_aff_convex _ _ _ hconv_S).2 ht₁ ht₂ ha hb hab⟩

/-- `doubledSquareComplex` is closed under every positive-radius local-isometry sector chord. -/
theorem doubledSquareComplex_sector_closed
    {θ_x θ_w r_x r_w : ℝ} (hθx : 0 ≤ θ_x) (hθw : 0 ≤ θ_w)
    (hpos : 0 < θ_x + θ_w) (hlt : θ_x + θ_w < π) (hrx : 0 < r_x) (hrw : 0 < r_w)
    {ρ : ℝ → DoubledSquarePoint}
    (hloc : ∀ u ∈ Icc (-θ_x) θ_w, ∃ ε > 0,
      ∀ u₁ ∈ Icc (-θ_x) θ_w ∩ Ioo (u - ε) (u + ε),
        ∀ u₂ ∈ Icc (-θ_x) θ_w ∩ Ioo (u - ε) (u + ε), dist (ρ u₁) (ρ u₂) = |u₁ - u₂|)
    (hx : rayPoint (ρ (-θ_x)) r_x ∈ doubledSquareComplex)
    (hw : rayPoint (ρ θ_w) r_w ∈ doubledSquareComplex) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      let z := (1 - t) • polar 0 r_x + t • polar (θ_x + θ_w) r_w
      rayPoint (ρ (-θ_x + z.arg)) ‖z‖ ∈ doubledSquareComplex := by
  have hconv := dsBound_convex_on_localIsometry_sector hθx hθw hpos hlt hrx hrw hloc
  have harg0 : (polar 0 r_x).arg = 0 := by
    have hre : (polar 0 r_x).re = r_x := by simp [polar]
    have him : (polar 0 r_x).im = 0 := by simp [polar]
    rw [Complex.arg_eq_zero_iff]; exact ⟨by linarith only [hre, hrx], him⟩
  have hnorm0 : ‖polar 0 r_x‖ = r_x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hrx.le, Complex.sq_norm, Complex.normSq_apply]
    simp [polar, sq]
  have harg1 : (polar (θ_x + θ_w) r_w).arg = θ_x + θ_w := by
    have hpe : polar (θ_x + θ_w) r_w = (r_w : ℂ) * Complex.exp (((θ_x + θ_w : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp only [polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
      · simp only [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    rw [hpe, Complex.arg_real_mul _ hrw, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith only [hpos, pi_pos], hlt.le⟩
  have hnorm1 : ‖polar (θ_x + θ_w) r_w‖ = r_w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hrw.le, Complex.sq_norm, Complex.normSq_apply]
    simp only [polar]
    have := sin_sq_add_cos_sq (θ_x + θ_w); nlinarith only [this]
  intro t ht
  have hcv := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul, sub_zero, one_smul, zero_smul, add_zero, zero_add, sub_self,
    mul_zero, mul_one, harg0, hnorm0, harg1, hnorm1, show -θ_x + (θ_x + θ_w) = θ_w by ring] at hcv
  change dsBound _ ≤ 1
  have h1 : dsBound (rayPoint (ρ (-θ_x)) r_x) ≤ 1 := hx
  have h2 : dsBound (rayPoint (ρ θ_w) r_w) ≤ 1 := hw
  nlinarith only [hcv, h1, h2, ht.1, ht.2]

/-- Explicit cone geodesic inside `doubledSquareComplex` between any two points of
`doubledSquareComplex` (also used for the circle-disk energy convexity). -/
theorem exists_geodesic_in_doubledSquareComplex
    {x y : PhysicalCone DoubledSquarePoint}
    (hx : x ∈ doubledSquareComplex) (hy : y ∈ doubledSquareComplex) :
    ∃ γ : ℝ → PhysicalCone DoubledSquarePoint,
      IsGeodesicBetween γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ doubledSquareComplex := by
  -- Helper: radial segment to/from apex stays in `doubledSquareComplex`
  have hscale : ∀ {z : PhysicalCone DoubledSquarePoint}, z ∈ doubledSquareComplex →
      ∀ c ∈ Icc (0 : ℝ) 1, scale c z ∈ doubledSquareComplex := by
    intro z hz c hc
    rcases eq_apex_or_rayPoint z with rfl | ⟨p, r, hr, rfl⟩
    · rw [scale_apex]; exact apex_mem_doubledSquareComplex
    · rw [scale_rayPoint p hc.1 hr.le]
      change dsBound (rayPoint p (c * r)) ≤ 1
      rw [dsBound_ray p (mul_nonneg hc.1 hr.le)]
      have hz' : r * dsProfile p ≤ 1 := by rwa [← dsBound_ray p hr.le]
      have hp0 : 0 ≤ dsProfile p := le_trans zero_le_one (dsProfile_bounds p).1
      nlinarith only [hc.1, hc.2, hz', hr, hp0]
  rcases eq_apex_or_rayPoint x with rfl | ⟨α, r_x, hrx, rfl⟩
  · refine ⟨fun t ↦ scale t y, ⟨⟨fun s hs t ht ↦ ?_⟩, scale_zero y, scale_one y⟩,
      fun t ht ↦ hscale hy t ht⟩
    rw [scale_zero, scale_one, dist_apex_left, dist_scale_scale y hs.1 ht.1]
  rcases eq_apex_or_rayPoint y with rfl | ⟨β, r_y, hry, rfl⟩
  · refine ⟨fun t ↦ scale (1 - t) (rayPoint α r_x),
      ⟨⟨fun s hs t ht ↦ ?_⟩, by dsimp only; rw [sub_zero, scale_one], by dsimp only; rw [sub_self, scale_zero]⟩,
      fun t ht ↦ hscale hx (1 - t) ⟨sub_nonneg.mpr ht.2, by linarith only [ht.1]⟩⟩
    rw [sub_zero, sub_self, scale_one, scale_zero, dist_apex_right,
      dist_scale_scale _ (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)]
    rw [show (1 - t) - (1 - s) = -(t - s) by ring, abs_neg]
  by_cases hαβ : α = β
  · subst hαβ
    let γ : ℝ → PhysicalCone DoubledSquarePoint := fun t ↦ rayPoint α ((1 - t) * r_x + t * r_y)
    have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) * r_x + t * r_y := fun t ht ↦
      by nlinarith only [ht.1, ht.2, hrx, hry]
    refine ⟨γ, ⟨⟨fun s hs t ht ↦ ?_⟩, by simp [γ], by simp [γ]⟩, fun t ht ↦ ?_⟩
    · simp only [γ, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
      rw [dist_rayPoint_same α (hnn s hs) (hnn t ht), dist_rayPoint_same α hrx.le hry.le,
        show ((1 - s) * r_x + s * r_y) - ((1 - t) * r_x + t * r_y) = (t - s) * (r_x - r_y) by ring,
        abs_mul]
    · change dsBound (rayPoint α ((1 - t) * r_x + t * r_y)) ≤ 1
      rw [dsBound_ray α (hnn t ht)]
      have hx' : r_x * dsProfile α ≤ 1 := by rwa [← dsBound_ray α hrx.le]
      have hy' : r_y * dsProfile α ≤ 1 := by rwa [← dsBound_ray α hry.le]
      nlinarith only [ht.1, ht.2, hx', hy']
  · have hd_pos : 0 < dist α β := dist_pos.mpr hαβ
    by_cases hπ : π ≤ dist α β
    · -- Through apex at `t_* = r_x / (r_x + r_y)`
      set S := r_x + r_y
      have hS : 0 < S := by linarith only [hrx, hry]
      let γ : ℝ → PhysicalCone DoubledSquarePoint := fun t ↦
        if t * S ≤ r_x then rayPoint α (r_x - t * S) else rayPoint β (t * S - r_x)
      have hdist_xy : dist (rayPoint α r_x) (rayPoint β r_y) = S := by
        rw [← sq_eq_sq₀ dist_nonneg hS.le, dist_sq_rayPoint α β hrx.le hry.le,
          min_eq_left hπ, cos_pi]
        ring
      have hγ0 : γ 0 = rayPoint α r_x := by simp [γ, hrx.le]
      have hγ1 : γ 1 = rayPoint β r_y := by
        simp only [γ, one_mul, S]
        rw [ite_eq_right (by linarith only [hry]), show r_x + r_y - r_x = r_y by ring]
      refine ⟨γ, ⟨⟨fun s hs t ht ↦ ?_⟩, hγ0, hγ1⟩, fun t ht ↦ ?_⟩
      · rw [hγ0, hγ1, hdist_xy]
        dsimp only [γ]
        split_ifs with hs1 ht1 ht1
        · rw [dist_rayPoint_same α (by linarith only [hs1]) (by linarith only [ht1]),
            show (r_x - s * S) - (r_x - t * S) = (t - s) * S by ring, abs_mul, abs_of_pos hS]
        · push Not at ht1
          rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hS.le),
            dist_sq_rayPoint α β (by linarith only [hs1]) (by linarith only [ht1]),
            min_eq_left hπ, cos_pi, abs_of_nonneg (by nlinarith only [hs1, ht1, hS])]
          ring
        · push Not at hs1
          rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hS.le),
            dist_sq_rayPoint β α (by linarith only [hs1]) (by linarith only [ht1]),
            dist_comm, min_eq_left hπ, cos_pi, abs_of_nonpos (by nlinarith only [hs1, ht1, hS])]
          ring
        · push Not at hs1 ht1
          rw [dist_rayPoint_same β (by linarith only [hs1]) (by linarith only [ht1]),
            show (s * S - r_x) - (t * S - r_x) = -(t - s) * S by ring, abs_mul, abs_neg,
            abs_of_pos hS]
      · dsimp only [γ]
        split_ifs with ht1
        · have : rayPoint α (r_x - t * S) = scale ((r_x - t * S) / r_x) (rayPoint α r_x) := by
            rw [scale_rayPoint α (div_nonneg (by linarith only [ht1]) hrx.le) hrx.le,
              div_mul_cancel₀ _ hrx.ne']
          rw [this]
          exact hscale hx _ ⟨div_nonneg (by linarith only [ht1]) hrx.le,
            (div_le_one hrx).mpr (by nlinarith only [ht.1, hS])⟩
        · push Not at ht1
          have : rayPoint β (t * S - r_x) = scale ((t * S - r_x) / r_y) (rayPoint β r_y) := by
            rw [scale_rayPoint β (div_nonneg (by linarith only [ht1]) hry.le) hry.le,
              div_mul_cancel₀ _ hry.ne']
          rw [this]
          exact hscale hy _ ⟨div_nonneg (by linarith only [ht1]) hry.le,
            (div_le_one hry).mpr (by nlinarith only [ht.2, hS])⟩
    · push Not at hπ
      obtain ⟨η, hη⟩ := doubledSquare_geodesicSpace.exists_geodesic α β
      set L := dist α β
      let ρ : ℝ → DoubledSquarePoint := fun u ↦ η (u / L)
      have hρ_iso : ∀ u₁ ∈ Icc 0 L, ∀ u₂ ∈ Icc 0 L, dist (ρ u₁) (ρ u₂) = |u₁ - u₂| := by
        intro u₁ hu₁ u₂ hu₂
        have := hη.1.dist_eq (u₁ / L) ⟨div_nonneg hu₁.1 hd_pos.le, (div_le_one hd_pos).mpr hu₁.2⟩
          (u₂ / L) ⟨div_nonneg hu₂.1 hd_pos.le, (div_le_one hd_pos).mpr hu₂.2⟩
        rw [hη.2.1, hη.2.2] at this
        rw [show ρ u₁ = η (u₁ / L) from rfl, show ρ u₂ = η (u₂ / L) from rfl, this,
          ← sub_div, abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne', abs_sub_comm]
      have hρ_loc : ∀ u ∈ Icc (-0) L, ∃ ε > 0,
          ∀ u₁ ∈ Icc (-0) L ∩ Ioo (u - ε) (u + ε),
            ∀ u₂ ∈ Icc (-0) L ∩ Ioo (u - ε) (u + ε), dist (ρ u₁) (ρ u₂) = |u₁ - u₂| := by
        intro u _
        refine ⟨1, one_pos, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
        rw [neg_zero] at hu₁ hu₂
        exact hρ_iso u₁ hu₁.1 u₂ hu₂.1
      let z : ℝ → ℂ := fun t ↦ (1 - t) • polar 0 r_x + t • polar L r_y
      let γ : ℝ → PhysicalCone DoubledSquarePoint := fun t ↦ rayPoint (ρ (z t).arg) ‖z t‖
      have hdom := doubledSquareComplex_sector_closed (θ_x := 0) (θ_w := L) le_rfl hd_pos.le
        (by linarith only [hd_pos]) (by linarith only [hπ]) hrx hry hρ_loc
        (by simpa [ρ, hη.2.1] using hx) (by simpa [ρ, div_self hd_pos.ne', hη.2.2] using hy)
      have hz_sec : ∀ t ∈ Icc (0 : ℝ) 1, (z t).arg ∈ Icc 0 L := by
        intro t ht
        have h0 : polar 0 r_x ∈ closedSector L := by
          rw [closedSector, mem_ofPred_eq]
          have hs := sin_pos_of_pos_of_lt_pi hd_pos hπ
          simp only [polar, cos_zero, sin_zero, mul_one, mul_zero]
          exact ⟨le_rfl, by nlinarith only [hrx, hs]⟩
        have h1 : polar L r_y ∈ closedSector L := by
          rw [closedSector, mem_ofPred_eq]
          have hs := sin_pos_of_pos_of_lt_pi hd_pos hπ
          simp only [polar]
          exact ⟨by nlinarith only [hry, hs], by nlinarith only [hry]⟩
        exact arg_mem_of_mem_closedSector hd_pos
          ((convex_closedSector L) h0 h1 (sub_nonneg.mpr ht.2) ht.1 (by ring))
      have harg0 : (polar 0 r_x).arg = 0 := by
        rw [Complex.arg_eq_zero_iff]; simp [polar, hrx.le]
      have hnorm0 : ‖polar 0 r_x‖ = r_x := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hrx.le, Complex.sq_norm, Complex.normSq_apply]; simp [polar, sq]
      have harg1 : (polar L r_y).arg = L := by
        have hpe : polar L r_y = (r_y : ℂ) * Complex.exp ((L : ℂ) * Complex.I) := by
          apply Complex.ext
          · simp only [polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
          · simp only [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        rw [hpe, Complex.arg_real_mul _ hry, Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith only [hd_pos, pi_pos], hπ.le⟩
      have hnorm1 : ‖polar L r_y‖ = r_y := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hry.le, Complex.sq_norm, Complex.normSq_apply]
        simp only [polar]; have := sin_sq_add_cos_sq L; nlinarith only [this]
      have hγ0 : γ 0 = rayPoint α r_x := by
        simp only [γ, z, sub_zero, one_smul, zero_smul, add_zero, harg0, hnorm0, ρ, zero_div, hη.2.1]
      have hγ1 : γ 1 = rayPoint β r_y := by
        simp only [γ, z, sub_self, zero_smul, one_smul, zero_add, harg1, hnorm1, ρ,
          div_self hd_pos.ne', hη.2.2]
      have hdist_γ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = ‖z s - z t‖ := by
        intro s hs t ht
        rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg _), dist_sq_rayPoint _ _ (norm_nonneg _) (norm_nonneg _),
          hρ_iso _ (hz_sec s hs) _ (hz_sec t ht)]
        have hlt_pi : |(z s).arg - (z t).arg| ≤ π :=
          abs_le.mpr ⟨by linarith only [(hz_sec s hs).1, (hz_sec t ht).2, hπ],
            by linarith only [(hz_sec s hs).2, (hz_sec t ht).1, hπ]⟩
        rw [min_eq_right hlt_pi, cos_abs]
        have hsre := polar_re_eq_norm_cos (z s)
        have hsim := polar_im_eq_norm_sin (z s)
        have htre := polar_re_eq_norm_cos (z t)
        have htim := polar_im_eq_norm_sin (z t)
        have hs2 : ‖z s‖ ^ 2 = (z s).re ^ 2 + (z s).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have ht2 : ‖z t‖ ^ 2 = (z t).re ^ 2 + (z t).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hst2 : ‖z s - z t‖ ^ 2 = ((z s).re - (z t).re) ^ 2 + ((z s).im - (z t).im) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
        rw [cos_sub, hs2, ht2, hst2]
        have hcross : ‖z s‖ * ‖z t‖ * (cos (z s).arg * cos (z t).arg + sin (z s).arg * sin (z t).arg) =
            (z s).re * (z t).re + (z s).im * (z t).im := by
          calc ‖z s‖ * ‖z t‖ * (cos (z s).arg * cos (z t).arg + sin (z s).arg * sin (z t).arg)
              = (‖z s‖ * cos (z s).arg) * (‖z t‖ * cos (z t).arg) +
                (‖z s‖ * sin (z s).arg) * (‖z t‖ * sin (z t).arg) := by ring
            _ = (z s).re * (z t).re + (z s).im * (z t).im := by rw [hsre, htre, hsim, htim]
        nlinarith only [hcross]
      refine ⟨γ, ⟨⟨fun s hs t ht ↦ ?_⟩, hγ0, hγ1⟩, fun t ht ↦ ?_⟩
      · rw [hdist_γ s hs t ht, hdist_γ 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩]
        have hdiff : z s - z t = (t - s) • (z 0 - z 1) := by
          simp only [z, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
          module
        rw [hdiff, norm_smul, Real.norm_eq_abs]
      · simpa only [neg_zero, zero_add] using hdom t ht

noncomputable instance : GeodesicSpace doubledSquareComplex := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨γ, hγ, hmem⟩ := exists_geodesic_in_doubledSquareComplex x.2 y.2
  refine ⟨fun t ↦ if h : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hmem t h⟩ else x, ⟨fun s hs t ht ↦ ?_⟩, ?_, ?_⟩
  · simp only [hs, ht, dite_true, show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩,
      show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩]
    exact hγ.1.dist_eq s hs t ht
  · simp only [show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩, dite_true]
    exact Subtype.ext hγ.2.1
  · simp only [show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩, dite_true]
    exact Subtype.ext hγ.2.2

/-! ### Section 3: Part 1 — Every everywhere-finite energy on `doubledSquareComplex` satisfies AGS -/

/-- **Two-edge circle contraction forces the shifted energy to attain its minimum at `apex`.** -/
theorem doubledSquare_shiftEnergy_apex_min
    {φ : PhysicalCone DoubledSquarePoint → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hconv : MSConvex φ lam)
    (hdom_eq : dom φ = doubledSquareComplex) :
    ∀ y ∈ dom φ, shiftEnergy φ lam apex ≤ shiftEnergy φ lam y := by
  have hl := dsLength_pos
  have h2l_lt_pi : 2 * dsLength < π := by unfold dsLength; linarith only [pi_pos]
  have hcos_pos : 0 < cos dsLength :=
    cos_pos_of_mem_Ioo ⟨by unfold dsLength; linarith only [pi_pos], dsLength_lt_half_pi⟩
  have hcos_lt_one : cos dsLength < 1 := by
    have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hl.le, by unfold dsLength; linarith only [pi_pos]⟩ hl
    rwa [cos_zero] at this
  have hψ_bot : NeverBot (shiftEnergy φ lam) := shiftEnergy_neverBot hbot lam
  have hψ_lsc : LowerSemicontinuous (shiftEnergy φ lam) := shiftEnergy_lsc hbot hlsc lam
  have hψ_conv : MSConvex (shiftEnergy φ lam) 0 := shiftEnergy_msConvex hbot hconv
  intro y hy
  rcases eq_apex_or_rayPoint y with rfl | ⟨p₀, r₀, hr₀, rfl⟩
  · exact le_rfl
  obtain ⟨k, s₀, hs₀⟩ := exists_dsTwoEdgeLoop_mem p₀
  -- Define sequence `y_n = rayPoint (dsTwoEdgeLoop k (s₀ + n * dsLength)) (r₀ * (cos dsLength) ^ n)`
  let y_seq : ℕ → PhysicalCone DoubledSquarePoint := fun n ↦
    rayPoint (dsTwoEdgeLoop k (s₀ + (n : ℝ) * dsLength)) (r₀ * (cos dsLength) ^ n)
  have hy_step : ∀ n : ℕ, y_seq n ∈ doubledSquareComplex ∧
      shiftEnergy φ lam (y_seq n) ≤ shiftEnergy φ lam (rayPoint p₀ r₀) := by
    intro n
    induction n with
    | zero =>
      simp only [y_seq, Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one, hs₀]
      exact ⟨hdom_eq ▸ hy, le_rfl⟩
    | succ n ih =>
      set s_n := s₀ + (n : ℝ) * dsLength
      set r_n := r₀ * (cos dsLength) ^ n
      have hr_n : 0 < r_n := mul_pos hr₀ (pow_pos hcos_pos n)
      let ρ : ℝ → DoubledSquarePoint := fun u ↦ dsTwoEdgeLoop k (s_n + u)
      have hloc : ∀ u ∈ Icc (-0) (2 * dsLength), ∃ ε > 0,
          ∀ u₁ ∈ Icc (-0) (2 * dsLength) ∩ Ioo (u - ε) (u + ε),
            ∀ u₂ ∈ Icc (-0) (2 * dsLength) ∩ Ioo (u - ε) (u + ε), dist (ρ u₁) (ρ u₂) = |u₁ - u₂| := by
        intro u _
        refine ⟨dsLength / 2, by linarith only [hl], fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
        have := dsTwoEdgeLoop_localIsometry k (s_n + u) (s_n + u₁)
          ⟨by linarith only [hu₁.2.1], by linarith only [hu₁.2.2]⟩
          (s_n + u₂) ⟨by linarith only [hu₂.2.1], by linarith only [hu₂.2.2]⟩
        simpa only [ρ, show (s_n + u₁) - (s_n + u₂) = u₁ - u₂ by ring] using this
      have hstart : rayPoint (ρ (-0)) r_n = y_seq n := by simp [ρ, y_seq, s_n, r_n]
      have hend : rayPoint (ρ (2 * dsLength)) r_n = y_seq n := by
        simp only [ρ, y_seq, s_n, r_n]
        have hper : dsTwoEdgeLoop k (s_n + 2 * dsLength) = dsTwoEdgeLoop k s_n := by
          have h2l : 0 < 2 * dsLength := by linarith only [hl]
          unfold dsTwoEdgeLoop
          have hdiv : (s_n + 2 * dsLength) / (2 * dsLength) = s_n / (2 * dsLength) + 1 := by
            rw [add_div, div_self h2l.ne']
          have heq : s_n + 2 * dsLength - 2 * dsLength * (⌊(s_n + 2 * dsLength) / (2 * dsLength)⌋ : ℝ) =
              s_n - 2 * dsLength * (⌊s_n / (2 * dsLength)⌋ : ℝ) := by
            rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
          simp only [heq]
        rw [hper]
      have hsec_dom : ∀ t ∈ Icc (0 : ℝ) 1,
          let z := (1 - t) • polar 0 r_n + t • polar (2 * dsLength) r_n
          rayPoint (ρ (0 + z.arg)) ‖z‖ ∈ dom φ := by
        intro t ht
        rw [hdom_eq]
        simpa only [neg_zero, zero_add] using
          doubledSquareComplex_sector_closed le_rfl (by linarith only [hl])
            (by linarith only [hl]) (by linarith only [h2l_lt_pi]) hr_n hr_n hloc
            (hstart.symm ▸ ih.1) (hend.symm ▸ ih.1) t ht
      have hz0_sec : polar 0 r_n ∈ closedSector (2 * dsLength - 0) := by
        rw [sub_zero, closedSector, mem_ofPred_eq]
        have hs := sin_pos_of_pos_of_lt_pi (by linarith only [hl]) h2l_lt_pi
        simp only [polar, cos_zero, sin_zero, mul_one, mul_zero]
        exact ⟨le_rfl, by nlinarith only [hr_n, hs]⟩
      have hz1_sec : polar (2 * dsLength) r_n ∈ closedSector (2 * dsLength - 0) := by
        rw [sub_zero, closedSector, mem_ofPred_eq]
        have hs := sin_pos_of_pos_of_lt_pi (by linarith only [hl]) h2l_lt_pi
        simp only [polar]
        exact ⟨by nlinarith only [hr_n, hs], by nlinarith only [hr_n]⟩
      have hne0 : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • polar 0 r_n + t • polar (2 * dsLength) r_n ≠ 0 := by
        intro t ht hzero
        have hsq : ‖(1 - t) • polar 0 r_n + t • polar (2 * dsLength) r_n‖ ^ 2 =
            (1 - t) ^ 2 * r_n ^ 2 + t ^ 2 * r_n ^ 2 + 2 * (1 - t) * t * r_n ^ 2 * cos (2 * dsLength) := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, polar, cos_zero, sin_zero,
            mul_one, mul_zero, zero_mul, sub_zero, add_zero]
          have hsc := sin_sq_add_cos_sq (2 * dsLength)
          calc ((1 - t) * r_n + t * (r_n * cos (2 * dsLength))) *
                  ((1 - t) * r_n + t * (r_n * cos (2 * dsLength))) +
                (0 + t * (r_n * sin (2 * dsLength))) * (0 + t * (r_n * sin (2 * dsLength)))
              = (1 - t) ^ 2 * r_n ^ 2 + t ^ 2 * r_n ^ 2 * (sin (2 * dsLength) ^ 2 + cos (2 * dsLength) ^ 2) +
                2 * (1 - t) * t * r_n ^ 2 * cos (2 * dsLength) := by ring
            _ = (1 - t) ^ 2 * r_n ^ 2 + t ^ 2 * r_n ^ 2 +
                2 * (1 - t) * t * r_n ^ 2 * cos (2 * dsLength) := by rw [hsc, mul_one]
        rw [hzero, norm_zero, zero_pow two_ne_zero] at hsq
        have hcos_gt : -1 < cos (2 * dsLength) := by
          have := strictAntiOn_cos ⟨by linarith only [hl], h2l_lt_pi.le⟩ ⟨pi_pos.le, le_rfl⟩ h2l_lt_pi
          rwa [cos_pi] at this
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · nlinarith only [hsq, hr_n]
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · nlinarith only [hsq, hr_n]
        have hprod : 0 < 2 * (1 - t) * t * r_n ^ 2 := by
          have : 0 < 1 - t := sub_pos.mpr ht1; positivity
        have hgt : -2 * (1 - t) * t * r_n ^ 2 < 2 * (1 - t) * t * r_n ^ 2 * cos (2 * dsLength) := by
          nlinarith only [hprod, hcos_gt]
        nlinarith only [hsq, hgt, sq_nonneg ((1 - t) * r_n - t * r_n)]
      have hcv := doubledSquareLink.convex_along_localIsometry_sector
        (a := 0) (b := 2 * dsLength) (by linarith only [hl]) (by linarith only [h2l_lt_pi])
        (by simpa [neg_zero] using hloc) hψ_bot hψ_conv hz0_sec hz1_sec hne0
        (fun t ht ↦ shiftEnergy_mem_dom.mpr (hsec_dom t ht))
      -- Evaluate at the midpoint `t = 1 / 2`: `z (1 / 2) = polar dsLength (r_n * cos dsLength)`!
      set z_mid : ℂ := (1 - (1 / 2 : ℝ)) • polar 0 r_n + (1 / 2 : ℝ) • polar (2 * dsLength) r_n
      have hz_mid_eq : z_mid = polar dsLength (r_n * cos dsLength) := by
        apply Complex.ext
        · simp only [z_mid, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, polar, cos_zero, sin_zero, mul_one, mul_zero,
            sub_zero, cos_two_mul]
          ring
        · simp only [z_mid, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, polar, cos_zero, sin_zero, mul_zero, zero_mul,
            add_zero, sin_two_mul]
          ring
      have harg_mid : z_mid.arg = dsLength := by
        rw [hz_mid_eq]
        have hpe : polar dsLength (r_n * cos dsLength) =
            ((r_n * cos dsLength : ℝ) : ℂ) * Complex.exp ((dsLength : ℂ) * Complex.I) := by
          apply Complex.ext
          · simp only [polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
          · simp only [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        rw [hpe, Complex.arg_real_mul _ (mul_pos hr_n hcos_pos), Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith only [hl, pi_pos], by linarith only [h2l_lt_pi, hl]⟩
      have hnorm_mid : ‖z_mid‖ = r_n * cos dsLength := by
        rw [hz_mid_eq, ← sq_eq_sq₀ (norm_nonneg _) (mul_pos hr_n hcos_pos).le, Complex.sq_norm,
          Complex.normSq_apply]
        simp only [polar]; have := sin_sq_add_cos_sq dsLength; nlinarith only [this]
      have hmid_pt : rayPoint (ρ (0 + z_mid.arg)) ‖z_mid‖ = y_seq (n + 1) := by
        rw [zero_add, harg_mid, hnorm_mid]
        simp only [ρ, y_seq, s_n, r_n, Nat.cast_add, Nat.cast_one, pow_succ]
        congr 1
        · congr 1; ring
        · ring
      have hmem_succ : y_seq (n + 1) ∈ doubledSquareComplex := by
        rw [← hmid_pt, ← hdom_eq]
        exact hsec_dom (1 / 2) ⟨by norm_num, by norm_num⟩
      have hcv_mid := hcv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      have harg0 : (polar 0 r_n).arg = 0 := by
        rw [Complex.arg_eq_zero_iff]; simp [polar, hr_n.le]
      have hnorm0 : ‖polar 0 r_n‖ = r_n := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hr_n.le, Complex.sq_norm, Complex.normSq_apply]; simp [polar, sq]
      have harg1 : (polar (2 * dsLength) r_n).arg = 2 * dsLength := by
        have hpe : polar (2 * dsLength) r_n = (r_n : ℂ) * Complex.exp (((2 * dsLength : ℝ) : ℂ) * Complex.I) := by
          apply Complex.ext
          · simp only [polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
          · simp only [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        rw [hpe, Complex.arg_real_mul _ hr_n, Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith only [hl, pi_pos], h2l_lt_pi.le⟩
      have hnorm1 : ‖polar (2 * dsLength) r_n‖ = r_n := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hr_n.le, Complex.sq_norm, Complex.normSq_apply]
        simp only [polar]; have := sin_sq_add_cos_sq (2 * dsLength); nlinarith only [this]
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, sub_zero, one_smul, zero_smul, add_zero,
        sub_self, harg0, hnorm0, harg1, hnorm1] at hcv_mid
      have hmid_val : (shiftEnergy φ lam (y_seq (n + 1))).toReal ≤ (shiftEnergy φ lam (y_seq n)).toReal := by
        have h0_eq : rayPoint (ρ 0) r_n = y_seq n := by simpa [neg_zero] using hstart
        have h1_eq : rayPoint (ρ (2 * dsLength)) r_n = y_seq n := hend
        have hmid_eq' : rayPoint (ρ z_mid.arg) ‖z_mid‖ = y_seq (n + 1) := by
          simpa [zero_add] using hmid_pt
        have hhalf_eq : (1 - (1 / 2 : ℝ)) • polar 0 r_n + (1 / 2 : ℝ) • polar (2 * dsLength) r_n = z_mid := rfl
        rw [hhalf_eq, hmid_eq', h0_eq, h1_eq] at hcv_mid
        linarith only [hcv_mid]
      have hsucc_lt : shiftEnergy φ lam (y_seq (n + 1)) < ⊤ :=
        shiftEnergy_mem_dom.mpr (hdom_eq.symm ▸ hmem_succ)
      have hn_lt : shiftEnergy φ lam (y_seq n) < ⊤ :=
        shiftEnergy_mem_dom.mpr (hdom_eq.symm ▸ ih.1)
      have hle_n : shiftEnergy φ lam (y_seq (n + 1)) ≤ shiftEnergy φ lam (y_seq n) := by
        rw [← EReal.coe_toReal hsucc_lt.ne (hψ_bot _), ← EReal.coe_toReal hn_lt.ne (hψ_bot _),
          EReal.coe_le_coe_iff]
        exact hmid_val
      exact ⟨hmem_succ, hle_n.trans ih.2⟩
  -- Pass `n → ∞`: `y_seq n → apex` and `shiftEnergy` is lower semicontinuous!
  have htend : Tendsto y_seq atTop (𝓝 apex) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ ↦ r₀ * (cos dsLength) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hcos_pos.le hcos_lt_one).const_mul r₀
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist : dist (y_seq n) apex = r₀ * (cos dsLength) ^ n := by
      rw [dist_apex_right, radius_rayPoint _ (mul_pos hr₀ (pow_pos hcos_pos n)).le]
    rw [hdist]
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hr₀ (pow_pos hcos_pos n))] at this
  by_contra hlt
  push Not at hlt
  have hev := htend.eventually (hψ_lsc apex (shiftEnergy φ lam (rayPoint p₀ r₀)) hlt)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact not_lt_of_ge (hy_step N).2 (hN N le_rfl)

/-- **Proposition (*The doubled square*, Part 1 — ambient cone form):**
Every lower semicontinuous weakly geodesically `λ`-convex energy on `PhysicalCone DoubledSquarePoint`
with exact domain `doubledSquareComplex` satisfies the AGS joint comparison at `λ` for all
`τ > 0` with `1 / τ + λ > 0`. -/
theorem doubledSquare_positive_jointComparison
    {φ : PhysicalCone DoubledSquarePoint → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hconv : MSConvex φ lam)
    (hdom_eq : dom φ = doubledSquareComplex)
    {a x w : PhysicalCone DoubledSquarePoint}
    (ha : a ∈ doubledSquareComplex) (hx : x ∈ doubledSquareComplex) (hw : w ∈ doubledSquareComplex) :
    JointComparisonOn φ lam {τ : ℝ | 0 < τ ∧ 0 < 1 / τ + lam} a x w := by
  have hap : apex ∈ dom φ := hdom_eq.symm ▸ apex_mem_doubledSquareComplex
  have hmin := doubledSquare_shiftEnergy_apex_min hbot hlsc hconv hdom_eq
  refine doubledSquareLink.apexMinimum_jointComparison_of_dom hbot hconv hap hmin
    (hdom_eq.symm ▸ ha) (hdom_eq.symm ▸ hx) (hdom_eq.symm ▸ hw) ?_
  intro θ_x θ_w r_x r_w hθx hθw hpos hlt hrx hrw ρ hloc hstart hend t ht
  rw [hdom_eq]
  exact doubledSquareComplex_sector_closed hθx hθw hpos hlt hrx hrw hloc
    (hstart.symm ▸ hx) (hend.symm ▸ hw) t ht

/-- **Proposition (*The doubled square*, Part 1 — compact subtype form):**
On the compact geodesic triangular complex `doubledSquareComplex` itself, every everywhere-finite
lower semicontinuous weakly geodesically `λ`-convex energy satisfies the AGS joint comparison
`JointComparisonOn` at `λ` for all `τ > 0` with `1 / τ + λ > 0`. -/
theorem doubledSquareComplex_everywhereFinite_jointComparison
    {φ : doubledSquareComplex → ℝ} {lam : ℝ}
    (hlsc : LowerSemicontinuous (fun y : doubledSquareComplex ↦ (φ y : EReal)))
    (hconv : MSConvex (fun y : doubledSquareComplex ↦ (φ y : EReal)) lam)
    (a x w : doubledSquareComplex) :
    JointComparisonOn (fun y : doubledSquareComplex ↦ (φ y : EReal)) lam
      {τ : ℝ | 0 < τ ∧ 0 < 1 / τ + lam} a x w := by
  classical
  -- Extend `φ` by `⊤` outside `doubledSquareComplex`
  let φ_ext : PhysicalCone DoubledSquarePoint → EReal := fun y ↦
    if h : y ∈ doubledSquareComplex then (φ ⟨y, h⟩ : EReal) else ⊤
  have hbot : NeverBot φ_ext := by
    intro y; dsimp only [φ_ext]; split_ifs
    · exact EReal.coe_ne_bot _
    · simp
  have hdom_eq : dom φ_ext = doubledSquareComplex := by
    ext y
    simp only [dom, mem_ofPred_eq, φ_ext]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_lt_top _⟩
    · exact ⟨fun hlt ↦ (lt_irrefl (⊤ : EReal) hlt).elim, fun hy ↦ (h hy).elim⟩
  have hlsc_ext : LowerSemicontinuous φ_ext := by
    intro y c hc
    by_cases hy : y ∈ doubledSquareComplex
    · have hlt : c < (φ ⟨y, hy⟩ : EReal) := by simpa [φ_ext, hy] using hc
      have hopen : IsOpen {z : doubledSquareComplex | c < (φ z : EReal)} :=
        hlsc.isOpen_preimage c
      obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen
      have hyU : y ∈ U := by
        have : (⟨y, hy⟩ : doubledSquareComplex) ∈ Subtype.val ⁻¹' U := by
          rw [hU_eq]; exact hlt
        exact this
      filter_upwards [hU_open.mem_nhds hyU] with z hz
      by_cases hzm : z ∈ doubledSquareComplex
      · have : (⟨z, hzm⟩ : doubledSquareComplex) ∈ Subtype.val ⁻¹' U := hz
        rw [hU_eq] at this
        simpa [φ_ext, hzm] using this
      · simp only [φ_ext, dite_eq_right hzm]
        exact lt_of_lt_of_le hc le_top
    · filter_upwards [isClosed_doubledSquareComplex.isOpen_compl.mem_nhds hy] with z hz
      simp only [φ_ext, dite_eq_right hz]
      exact lt_of_lt_of_le hc le_top
  have hconv_ext : MSConvex φ_ext lam := by
    intro p hp q hq
    have hp_m : p ∈ doubledSquareComplex := hdom_eq ▸ hp
    have hq_m : q ∈ doubledSquareComplex := hdom_eq ▸ hq
    obtain ⟨γ, hγ, hγ_cv⟩ := hconv ⟨p, hp_m⟩ (EReal.coe_lt_top _) ⟨q, hq_m⟩ (EReal.coe_lt_top _)
    refine ⟨fun t ↦ (γ t).1, ⟨⟨fun s hs t ht ↦ hγ.1.dist_eq s hs t ht⟩,
      congrArg Subtype.val hγ.2.1, congrArg Subtype.val hγ.2.2⟩, fun _ _ t ht ↦ ?_⟩
    have hcv := hγ_cv (EReal.coe_lt_top _) (EReal.coe_lt_top _) t ht
    have hdist : dist (γ 0) (γ 1) = dist (γ 0).1 (γ 1).1 := rfl
    simp only [φ_ext, (γ t).2, (γ 0).2, (γ 1).2, dite_true, ← hdist]
    exact hcv
  obtain ⟨γ, hγ0, hγ1, hγ_jc⟩ :=
    doubledSquare_positive_jointComparison hbot hlsc_ext hconv_ext hdom_eq a.2 x.2 w.2
  -- Verify `γ t ∈ doubledSquareComplex` for every `t ∈ [0, 1]` by testing any valid `τ`!
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ doubledSquareComplex := by
    intro t ht
    set τ₀ : ℝ := 1 / (max 0 (-lam) + 1)
    have hτ₀_pos : 0 < τ₀ := div_pos one_pos (by linarith only [le_max_left (0 : ℝ) (-lam)])
    have hτ₀_in : τ₀ ∈ {τ : ℝ | 0 < τ ∧ 0 < 1 / τ + lam} := by
      refine ⟨hτ₀_pos, ?_⟩
      rw [one_div_one_div]
      linarith only [le_max_right (0 : ℝ) (-lam)]
    have hdom0 : γ 0 ∈ dom (mmFunctional φ_ext τ₀ a.1) := by
      rw [hγ0]; simp [dom, mmFunctional, φ_ext, x.2, ← EReal.coe_add]
    have hdom1 : γ 1 ∈ dom (mmFunctional φ_ext τ₀ a.1) := by
      rw [hγ1]; simp [dom, mmFunctional, φ_ext, w.2, ← EReal.coe_add]
    have hle := hγ_jc τ₀ hτ₀_in hdom0 hdom1 t ht
    by_contra hnot
    have htop : φ_ext (γ t) = ⊤ := by simp [φ_ext, hnot]
    have hlhs : mmFunctional φ_ext τ₀ a.1 (γ t) = ⊤ := by
      simp [mmFunctional, htop]
    rw [hlhs] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  refine ⟨fun t ↦ if h : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hmem t h⟩ else x, ?_, ?_, fun τ hτ _ _ t ht ↦ ?_⟩
  · simp only [show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩, dite_true]
    exact Subtype.ext hγ0
  · simp only [show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩, dite_true]
    exact Subtype.ext hγ1
  · have hdom0 : γ 0 ∈ dom (mmFunctional φ_ext τ a.1) := by
      rw [hγ0]; simp [dom, mmFunctional, φ_ext, x.2, ← EReal.coe_add]
    have hdom1 : γ 1 ∈ dom (mmFunctional φ_ext τ a.1) := by
      rw [hγ1]; simp [dom, mmFunctional, φ_ext, w.2, ← EReal.coe_add]
    have hle := hγ_jc τ hτ hdom0 hdom1 t ht
    have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h0v : γ 0 ∈ doubledSquareComplex := hγ0.symm ▸ x.2
    have h1v : γ 1 ∈ doubledSquareComplex := hγ1.symm ▸ w.2
    have htv : γ t ∈ doubledSquareComplex := hmem t ht
    simp only [mmFunctional, ht, h0m, h1m, dite_true, Subtype.dist_eq]
    simpa only [mmFunctional, φ_ext, htv, h0v, h1v, dite_true] using hle

/-! ### Section 4: Part 2 — Circle-disk convex energy defeating AGS at every fixed modulus -/

/-- The theta book of opening `β = 3π/4 = 2 * dsLength ∈ (π/2, π)` whose two low pages form
the isometric circle of circumference `3π/2 = 4 * dsLength` in the doubled square. -/
noncomputable def dsCircleBook : ThetaBook where
  m := 3
  pages := le_rfl
  β := 2 * dsLength
  obtuse := by unfold dsLength; linarith only [pi_pos]
  short := by unfold dsLength; linarith only [pi_pos]

theorem dsCircleBook_period : 4 * dsLength = 2 * dsCircleBook.β := by
  change 4 * dsLength = 2 * (2 * dsLength); ring

/-- The isometric circle disk inside `doubledSquareComplex` (cone over the four `false`-edges
truncated by `doubledSquareComplex`). -/
def dsCircleDisk : Set (PhysicalCone DoubledSquarePoint) :=
  doubledSquareComplex ∩ Set.range (coneLift dsCircleEmbed)

/-- The extended-valued weakly convex energy supported on `dsCircleDisk`. -/
noncomputable def dsDiskEnergy (z : PhysicalCone DoubledSquarePoint) : EReal :=
  by
    classical
    exact if z ∈ dsCircleDisk then
      (dsCircleBook.cycleEnergy dsCircleBook_period 0 (coneLift dsFold z) : EReal)
    else ⊤

/-- Restriction of `dsDiskEnergy` to the compact complex `doubledSquareComplex`. -/
noncomputable def dsComplexDiskEnergy (z : doubledSquareComplex) : EReal :=
  dsDiskEnergy z.1

theorem dsCircleCone_isometry : Isometry (coneLift dsCircleEmbed) :=
  coneLift_isometry (0 : AddCircle (4 * dsLength)) dsCircleEmbed_isometry

theorem dsFold_coneLift_leftInv (q : PhysicalCone (AddCircle (4 * dsLength))) :
    coneLift dsFold (coneLift dsCircleEmbed q) = q := by
  rcases eq_apex_or_rayPoint q with rfl | ⟨u, r, hr, rfl⟩
  · rfl
  · rw [coneLift_ray _ _ hr.le, coneLift_ray _ _ hr.le, dsCircleEmbed, dsFold_dsLiftArc]

theorem isClosed_dsCircleDisk : IsClosed dsCircleDisk :=
  isClosed_doubledSquareComplex.inter dsCircleCone_isometry.isClosedEmbedding.isClosed_range

theorem dsDiskEnergy_neverBot : NeverBot dsDiskEnergy := by
  intro z
  unfold dsDiskEnergy
  split_ifs
  · exact EReal.coe_ne_bot _
  · simp

theorem dsDiskEnergy_dom : dom dsDiskEnergy = dsCircleDisk := by
  ext z
  simp only [dom, mem_ofPred_eq, dsDiskEnergy]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_lt_top _⟩
  · exact ⟨fun hlt ↦ (lt_irrefl (⊤ : EReal) hlt).elim, fun hz ↦ (h hz).elim⟩

theorem apex_mem_dsCircleDisk : apex ∈ dsCircleDisk :=
  ⟨apex_mem_doubledSquareComplex, apex, rfl⟩

theorem dsDiskEnergy_lsc : LowerSemicontinuous dsDiskEnergy := by
  have hcont_fold : Continuous (coneLift dsFold) := by
    have h1 : ∀ x y, dist (coneLift dsFold x) (coneLift dsFold y) ≤ dist x y :=
      coneLift_nonexpansive (.vertex 0) dsFold_nonexpansive
    exact (LipschitzWith.of_dist_le_mul (K := 1) (fun x y ↦ by simpa using h1 x y)).continuous
  have hcont_val : Continuous (fun z ↦ dsCircleBook.cycleEnergy dsCircleBook_period 0 (coneLift dsFold z)) := by
    obtain ⟨L, hL, hlip⟩ := dsCircleBook.cycleEnergy_lipschitz dsCircleBook_period 0
    have hcont_c : Continuous (dsCircleBook.cycleEnergy dsCircleBook_period 0) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) (fun x y ↦ by
        rw [Real.dist_eq]; exact hlip x y)).continuous
    exact hcont_c.comp hcont_fold
  intro z c hc
  by_cases hz : z ∈ dsCircleDisk
  · have hlt : c < (dsCircleBook.cycleEnergy dsCircleBook_period 0 (coneLift dsFold z) : EReal) := by
      simpa only [dsDiskEnergy, ite_eq_left hz] using hc
    have hopen : IsOpen {w | c < (dsCircleBook.cycleEnergy dsCircleBook_period 0 (coneLift dsFold w) : EReal)} :=
      (EReal.continuous_coe_iff.mpr hcont_val).isOpen_preimage _ isOpen_Ioi
    filter_upwards [hopen.mem_nhds hlt] with w hw
    by_cases hwm : w ∈ dsCircleDisk
    · simpa only [dsDiskEnergy, ite_eq_left hwm] using hw
    · simp only [dsDiskEnergy, ite_eq_right hwm]; exact lt_of_lt_of_le hc le_top
  · filter_upwards [isClosed_dsCircleDisk.isOpen_compl.mem_nhds hz] with w hw
    simp only [dsDiskEnergy, ite_eq_right hw]; exact lt_of_lt_of_le hc le_top

/-- Helper: every geodesic in `PhysicalCone (AddCircle (4 * dsLength))` with endpoints mapping into
`doubledSquareComplex` stays inside `doubledSquareComplex` under `coneLift dsCircleEmbed`. -/
private theorem circle_geodesic_in_doubledSquareComplex
    {x' y' : PhysicalCone (AddCircle (4 * dsLength))}
    (hx : coneLift dsCircleEmbed x' ∈ doubledSquareComplex)
    (hy : coneLift dsCircleEmbed y' ∈ doubledSquareComplex) :
    ∃ γ' : ℝ → PhysicalCone (AddCircle (4 * dsLength)),
      IsGeodesicBetween γ' x' y' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, coneLift dsCircleEmbed (γ' t) ∈ doubledSquareComplex := by
  have hscale : ∀ {z : PhysicalCone DoubledSquarePoint}, z ∈ doubledSquareComplex →
      ∀ c ∈ Icc (0 : ℝ) 1, scale c z ∈ doubledSquareComplex := by
    intro z hz c hc
    rcases eq_apex_or_rayPoint z with rfl | ⟨p, r, hr, rfl⟩
    · rw [scale_apex]; exact apex_mem_doubledSquareComplex
    · rw [scale_rayPoint p hc.1 hr.le]
      change dsBound (rayPoint p (c * r)) ≤ 1
      rw [dsBound_ray p (mul_nonneg hc.1 hr.le)]
      have hz' : r * dsProfile p ≤ 1 := by rwa [← dsBound_ray p hr.le]
      have hp0 : 0 ≤ dsProfile p := le_trans zero_le_one (dsProfile_bounds p).1
      nlinarith only [hc.1, hc.2, hz', hr, hp0]
  rcases eq_apex_or_rayPoint x' with rfl | ⟨u, r_x, hrx, rfl⟩
  · refine ⟨fun t ↦ scale t y', ⟨⟨fun s hs t ht ↦ ?_⟩, scale_zero y', scale_one y'⟩, fun t ht ↦ ?_⟩
    · rw [scale_zero, scale_one, dist_apex_left, dist_scale_scale y' hs.1 ht.1]
    · have : coneLift dsCircleEmbed (scale t y') = scale t (coneLift dsCircleEmbed y') := by
        rcases eq_apex_or_rayPoint y' with rfl | ⟨v, r, hr, rfl⟩
        · rw [scale_apex]; change apex = scale t apex; exact (scale_apex t).symm
        · rw [scale_rayPoint v ht.1 hr.le, coneLift_ray _ _ (mul_nonneg ht.1 hr.le),
            coneLift_ray _ _ hr.le, scale_rayPoint _ ht.1 hr.le]
      rw [this]; exact hscale hy t ht
  rcases eq_apex_or_rayPoint y' with rfl | ⟨v, r_y, hry, rfl⟩
  · refine ⟨fun t ↦ scale (1 - t) (rayPoint u r_x),
      ⟨⟨fun s hs t ht ↦ ?_⟩, by dsimp only; rw [sub_zero, scale_one], by dsimp only; rw [sub_self, scale_zero]⟩,
      fun t ht ↦ ?_⟩
    · rw [sub_zero, sub_self, scale_one, scale_zero, dist_apex_right,
        dist_scale_scale _ (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2),
        show (1 - t) - (1 - s) = -(t - s) by ring, abs_neg]
    · dsimp only
      rw [scale_rayPoint u (sub_nonneg.mpr ht.2) hrx.le,
        coneLift_ray _ _ (mul_nonneg (sub_nonneg.mpr ht.2) hrx.le),
        ← scale_rayPoint _ (sub_nonneg.mpr ht.2) hrx.le, ← coneLift_ray dsCircleEmbed u hrx.le]
      exact hscale hx (1 - t) ⟨sub_nonneg.mpr ht.2, by linarith only [ht.1]⟩
  by_cases huv : u = v
  · subst huv
    let γ' : ℝ → PhysicalCone (AddCircle (4 * dsLength)) := fun t ↦ rayPoint u ((1 - t) * r_x + t * r_y)
    have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) * r_x + t * r_y := fun t ht ↦
      by nlinarith only [ht.1, ht.2, hrx, hry]
    refine ⟨γ', ⟨⟨fun s hs t ht ↦ ?_⟩, by simp [γ'], by simp [γ']⟩, fun t ht ↦ ?_⟩
    · simp only [γ', sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
      rw [dist_rayPoint_same u (hnn s hs) (hnn t ht), dist_rayPoint_same u hrx.le hry.le,
        show ((1 - s) * r_x + s * r_y) - ((1 - t) * r_x + t * r_y) = (t - s) * (r_x - r_y) by ring,
        abs_mul]
    · rw [show γ' t = rayPoint u ((1 - t) * r_x + t * r_y) from rfl, coneLift_ray _ _ (hnn t ht)]
      change dsBound (rayPoint (dsCircleEmbed u) ((1 - t) * r_x + t * r_y)) ≤ 1
      rw [dsBound_ray _ (hnn t ht)]
      rw [coneLift_ray _ _ hrx.le] at hx; rw [coneLift_ray _ _ hry.le] at hy
      have hx' : r_x * dsProfile (dsCircleEmbed u) ≤ 1 := by rwa [← dsBound_ray _ hrx.le]
      have hy' : r_y * dsProfile (dsCircleEmbed u) ≤ 1 := by rwa [← dsBound_ray _ hry.le]
      nlinarith only [ht.1, ht.2, hx', hy']
  · have hd_pos : 0 < dist u v := dist_pos.mpr huv
    by_cases hπ : π ≤ dist u v
    · set S := r_x + r_y
      have hS : 0 < S := by linarith only [hrx, hry]
      let γ' : ℝ → PhysicalCone (AddCircle (4 * dsLength)) := fun t ↦
        if t * S ≤ r_x then rayPoint u (r_x - t * S) else rayPoint v (t * S - r_x)
      have hdist_xy : dist (rayPoint u r_x) (rayPoint v r_y) = S := by
        rw [← sq_eq_sq₀ dist_nonneg hS.le, dist_sq_rayPoint u v hrx.le hry.le,
          min_eq_left hπ, cos_pi]; ring
      have hγ0 : γ' 0 = rayPoint u r_x := by simp [γ', hrx.le]
      have hγ1 : γ' 1 = rayPoint v r_y := by
        simp only [γ', one_mul, S]
        rw [ite_eq_right (by linarith only [hry]), show r_x + r_y - r_x = r_y by ring]
      refine ⟨γ', ⟨⟨fun s hs t ht ↦ ?_⟩, hγ0, hγ1⟩, fun t ht ↦ ?_⟩
      · rw [hγ0, hγ1, hdist_xy]; dsimp only [γ']
        split_ifs with hs1 ht1 ht1
        · rw [dist_rayPoint_same u (by linarith only [hs1]) (by linarith only [ht1]),
            show (r_x - s * S) - (r_x - t * S) = (t - s) * S by ring, abs_mul, abs_of_pos hS]
        · push Not at ht1
          rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hS.le),
            dist_sq_rayPoint u v (by linarith only [hs1]) (by linarith only [ht1]),
            min_eq_left hπ, cos_pi, abs_of_nonneg (by nlinarith only [hs1, ht1, hS])]; ring
        · push Not at hs1
          rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hS.le),
            dist_sq_rayPoint v u (by linarith only [hs1]) (by linarith only [ht1]),
            dist_comm, min_eq_left hπ, cos_pi, abs_of_nonpos (by nlinarith only [hs1, ht1, hS])]; ring
        · push Not at hs1 ht1
          rw [dist_rayPoint_same v (by linarith only [hs1]) (by linarith only [ht1]),
            show (s * S - r_x) - (t * S - r_x) = -(t - s) * S by ring, abs_mul, abs_neg,
            abs_of_pos hS]
      · dsimp only [γ']
        split_ifs with ht1
        · rw [coneLift_ray _ _ (by linarith only [ht1]),
            show rayPoint (dsCircleEmbed u) (r_x - t * S) =
              scale ((r_x - t * S) / r_x) (coneLift dsCircleEmbed (rayPoint u r_x)) by
              rw [coneLift_ray _ _ hrx.le, scale_rayPoint _ (div_nonneg (by linarith only [ht1]) hrx.le) hrx.le,
                div_mul_cancel₀ _ hrx.ne']]
          exact hscale hx _ ⟨div_nonneg (by linarith only [ht1]) hrx.le,
            (div_le_one hrx).mpr (by nlinarith only [ht.1, hS])⟩
        · push Not at ht1
          rw [coneLift_ray _ _ (by linarith only [ht1]),
            show rayPoint (dsCircleEmbed v) (t * S - r_x) =
              scale ((t * S - r_x) / r_y) (coneLift dsCircleEmbed (rayPoint v r_y)) by
              rw [coneLift_ray _ _ hry.le, scale_rayPoint _ (div_nonneg (by linarith only [ht1]) hry.le) hry.le,
                div_mul_cancel₀ _ hry.ne']]
          exact hscale hy _ ⟨div_nonneg (by linarith only [ht1]) hry.le,
            (div_le_one hry).mpr (by nlinarith only [ht.2, hS])⟩
    · push Not at hπ
      -- Build the isometric circle arc `η' : [0, L] → AddCircle (4 * dsLength)` from `u` to `v`!
      have h4l := four_dsLength_pos
      set d := dsCircleRep (v - u)
      have hd_mem : d ∈ Ico 0 (4 * dsLength) := dsCircleRep_mem (v - u)
      have hdu : (d : AddCircle (4 * dsLength)) = v - u := coe_dsCircleRep (v - u)
      have hdist_uv : dist u v = min d (4 * dsLength - d) := by
        have hsub : dist u v = dist (0 : AddCircle (4 * dsLength)) (d : AddCircle (4 * dsLength)) := by
          rw [hdu, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg, show u - v = -(v - u) by abel,
            norm_neg]
        rw [hsub, ← AddCircle.coe_zero]
        simpa only [sub_zero] using
          TetrahedralCycle.circle_dist_min h4l hd_mem.1 (by linarith only [hd_mem.2])
      set L := dist u v
      have hL_le_2l : L ≤ 2 * dsLength := by
        rw [show L = min d (4 * dsLength - d) from hdist_uv]
        rcases le_total d (2 * dsLength) with h | h
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith only [h])
      have hex_arc : ∃ η' : ℝ → AddCircle (4 * dsLength),
          η' 0 = u ∧ η' L = v ∧ ∀ s₁ ∈ Icc 0 L, ∀ s₂ ∈ Icc 0 L, dist (η' s₁) (η' s₂) = |s₁ - s₂| := by
        have hl := dsLength_pos
        by_cases hle : d ≤ 2 * dsLength
        · have hL_eq : L = d := by rw [hdist_uv, min_eq_left (by linarith only [hle])]
          refine ⟨fun s ↦ u + (s : AddCircle (4 * dsLength)),
            by simp, by dsimp only; rw [hL_eq, hdu, add_sub_cancel], fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
          rw [dist_add_left]
          rcases le_total s₁ s₂ with h12 | h21
          · rw [TetrahedralCycle.circle_dist_min h4l h12 (by linarith only [hs₁.1, hs₂.2, hL_le_2l, hl]),
              min_eq_left (by linarith only [hs₁.1, hs₂.2, hL_le_2l, hl]),
              abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
          · rw [dist_comm, TetrahedralCycle.circle_dist_min h4l h21 (by linarith only [hs₂.1, hs₁.2, hL_le_2l, hl]),
              min_eq_left (by linarith only [hs₂.1, hs₁.2, hL_le_2l, hl]),
              abs_of_nonneg (sub_nonneg.mpr h21)]
        · push Not at hle
          have hL_eq : L = 4 * dsLength - d := by rw [hdist_uv, min_eq_right (by linarith only [hle])]
          refine ⟨fun s ↦ u - (s : AddCircle (4 * dsLength)), by simp, ?_, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
          · dsimp only
            rw [hL_eq, AddCircle.coe_sub, AddCircle.coe_period, zero_sub, sub_neg_eq_add, hdu,
              add_sub_cancel]
          · rw [dist_sub_left]
            rcases le_total s₁ s₂ with h12 | h21
            · rw [TetrahedralCycle.circle_dist_min h4l h12 (by linarith only [hs₁.1, hs₂.2, hL_le_2l, hl]),
                min_eq_left (by linarith only [hs₁.1, hs₂.2, hL_le_2l, hl]),
                abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
            · rw [dist_comm, TetrahedralCycle.circle_dist_min h4l h21 (by linarith only [hs₂.1, hs₁.2, hL_le_2l, hl]),
                min_eq_left (by linarith only [hs₂.1, hs₁.2, hL_le_2l, hl]),
                abs_of_nonneg (sub_nonneg.mpr h21)]
      obtain ⟨η', hη0, hηL, hη_iso⟩ := hex_arc
      let z : ℝ → ℂ := fun t ↦ (1 - t) • polar 0 r_x + t • polar L r_y
      let γ' : ℝ → PhysicalCone (AddCircle (4 * dsLength)) := fun t ↦ rayPoint (η' (z t).arg) ‖z t‖
      have hz_sec : ∀ t ∈ Icc (0 : ℝ) 1, (z t).arg ∈ Icc 0 L := by
        intro t ht
        have h0 : polar 0 r_x ∈ closedSector L := by
          rw [closedSector, mem_ofPred_eq]
          have hs := sin_pos_of_pos_of_lt_pi hd_pos hπ
          simp only [polar, cos_zero, sin_zero, mul_one, mul_zero]
          exact ⟨le_rfl, by nlinarith only [hrx, hs]⟩
        have h1 : polar L r_y ∈ closedSector L := by
          rw [closedSector, mem_ofPred_eq]
          have hs := sin_pos_of_pos_of_lt_pi hd_pos hπ
          simp only [polar]
          exact ⟨by nlinarith only [hry, hs], by nlinarith only [hry]⟩
        exact arg_mem_of_mem_closedSector hd_pos
          ((convex_closedSector L) h0 h1 (sub_nonneg.mpr ht.2) ht.1 (by ring))
      have harg0 : (polar 0 r_x).arg = 0 := by
        rw [Complex.arg_eq_zero_iff]; simp [polar, hrx.le]
      have hnorm0 : ‖polar 0 r_x‖ = r_x := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hrx.le, Complex.sq_norm, Complex.normSq_apply]; simp [polar, sq]
      have harg1 : (polar L r_y).arg = L := by
        have hpe : polar L r_y = (r_y : ℂ) * Complex.exp ((L : ℂ) * Complex.I) := by
          apply Complex.ext
          · simp only [polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
          · simp only [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        rw [hpe, Complex.arg_real_mul _ hry, Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith only [hd_pos, pi_pos], hπ.le⟩
      have hnorm1 : ‖polar L r_y‖ = r_y := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hry.le, Complex.sq_norm, Complex.normSq_apply]
        simp only [polar]; have := sin_sq_add_cos_sq L; nlinarith only [this]
      have hγ0 : γ' 0 = rayPoint u r_x := by
        simp only [γ', z, sub_zero, one_smul, zero_smul, add_zero, harg0, hnorm0, hη0]
      have hγ1 : γ' 1 = rayPoint v r_y := by
        simp only [γ', z, sub_self, zero_smul, one_smul, zero_add, harg1, hnorm1, hηL]
      have hdist_γ' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ' s) (γ' t) = ‖z s - z t‖ := by
        intro s hs t ht
        rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg _), dist_sq_rayPoint _ _ (norm_nonneg _) (norm_nonneg _),
          hη_iso _ (hz_sec s hs) _ (hz_sec t ht)]
        have hlt_pi : |(z s).arg - (z t).arg| ≤ π :=
          abs_le.mpr ⟨by linarith only [(hz_sec s hs).1, (hz_sec t ht).2, hπ],
            by linarith only [(hz_sec s hs).2, (hz_sec t ht).1, hπ]⟩
        rw [min_eq_right hlt_pi, cos_abs]
        have hsre := polar_re_eq_norm_cos (z s)
        have hsim := polar_im_eq_norm_sin (z s)
        have htre := polar_re_eq_norm_cos (z t)
        have htim := polar_im_eq_norm_sin (z t)
        have hs2 : ‖z s‖ ^ 2 = (z s).re ^ 2 + (z s).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have ht2 : ‖z t‖ ^ 2 = (z t).re ^ 2 + (z t).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hst2 : ‖z s - z t‖ ^ 2 = ((z s).re - (z t).re) ^ 2 + ((z s).im - (z t).im) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
        rw [cos_sub, hs2, ht2, hst2]
        have hcross : ‖z s‖ * ‖z t‖ * (cos (z s).arg * cos (z t).arg + sin (z s).arg * sin (z t).arg) =
            (z s).re * (z t).re + (z s).im * (z t).im := by
          calc ‖z s‖ * ‖z t‖ * (cos (z s).arg * cos (z t).arg + sin (z s).arg * sin (z t).arg)
              = (‖z s‖ * cos (z s).arg) * (‖z t‖ * cos (z t).arg) +
                (‖z s‖ * sin (z s).arg) * (‖z t‖ * sin (z t).arg) := by ring
            _ = (z s).re * (z t).re + (z s).im * (z t).im := by rw [hsre, htre, hsim, htim]
        nlinarith only [hcross]
      have hdom := doubledSquareComplex_sector_closed (θ_x := 0) (θ_w := L) le_rfl hd_pos.le
        (by linarith only [hd_pos]) (by linarith only [hπ]) hrx hry
        (ρ := fun s ↦ dsCircleEmbed (η' s))
        (fun s _ ↦ ⟨1, one_pos, fun s₁ hs₁ s₂ hs₂ ↦ by
          rw [neg_zero] at hs₁ hs₂
          rw [dsCircleEmbed_isometry.dist_eq, hη_iso s₁ hs₁.1 s₂ hs₂.1]⟩)
        (by rw [neg_zero, hη0, ← coneLift_ray dsCircleEmbed u hrx.le]; exact hx)
        (by rw [hηL, ← coneLift_ray dsCircleEmbed v hry.le]; exact hy)
      refine ⟨γ', ⟨⟨fun s hs t ht ↦ ?_⟩, hγ0, hγ1⟩, fun t ht ↦ ?_⟩
      · rw [hdist_γ' s hs t ht, hdist_γ' 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩]
        have hdiff : z s - z t = (t - s) • (z 0 - z 1) := by
          simp only [z, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
          module
        rw [hdiff, norm_smul, Real.norm_eq_abs]
      · rw [show γ' t = rayPoint (η' (z t).arg) ‖z t‖ from rfl, coneLift_ray _ _ (norm_nonneg _)]
        simpa only [neg_zero, zero_add] using hdom t ht

theorem dsDiskEnergy_msConvex : MSConvex dsDiskEnergy 0 := by
  intro x hx y hy
  rw [dsDiskEnergy_dom] at hx hy
  obtain ⟨x', rfl⟩ := hx.2
  obtain ⟨y', rfl⟩ := hy.2
  obtain ⟨γ', hγ', hmem⟩ := circle_geodesic_in_doubledSquareComplex hx.1 hy.1
  let γ : ℝ → PhysicalCone DoubledSquarePoint := fun t ↦ coneLift dsCircleEmbed (γ' t)
  have hγ : IsGeodesicBetween γ (coneLift dsCircleEmbed x') (coneLift dsCircleEmbed y') :=
    ⟨⟨fun s hs t ht ↦ by simpa only [γ, dsCircleCone_isometry.dist_eq] using hγ'.1.dist_eq s hs t ht⟩,
      congrArg (coneLift dsCircleEmbed) hγ'.2.1, congrArg (coneLift dsCircleEmbed) hγ'.2.2⟩
  refine ⟨γ, hγ, fun _ _ t ht ↦ ?_⟩
  have hcv := (dsCircleBook.cycleEnergy_convex_on_chord dsCircleBook_period 0 hγ'.1).2
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hcv
  have hmem_t : γ t ∈ dsCircleDisk := ⟨hmem t ht, γ' t, rfl⟩
  have hmem_0 : γ 0 ∈ dsCircleDisk := ⟨hmem 0 ⟨le_rfl, zero_le_one⟩, γ' 0, rfl⟩
  have hmem_1 : γ 1 ∈ dsCircleDisk := ⟨hmem 1 ⟨zero_le_one, le_rfl⟩, γ' 1, rfl⟩
  simp only [dsDiskEnergy, ite_eq_left hmem_t, ite_eq_left hmem_0, ite_eq_left hmem_1,
    γ, dsFold_coneLift_leftInv, zero_div, zero_mul, sub_zero, EReal.coe_le_coe_iff]
  exact hcv

/-- Explicit step-size threshold `τ₀ > 0` below which the anchor and both exact minimizers of
`dsCircleBook.cycleEnergy` stay inside the closed apex ball of radius `cos(l/2) ⊆ doubledSquareComplex`. -/
noncomputable def dsMinStepBound : ℝ :=
  cos (dsLength / 2) / (dsCircleBook.tangentFactor + dsCircleBook.normalFactor + 1)

theorem dsMinStepBound_pos : 0 < dsMinStepBound := by
  have hf := dsCircleBook.factors_pos
  exact div_pos cos_half_dsLength_pos (by linarith only [hf.1, hf.2])

/-- **Two distinct exact proximal minimizers of `dsDiskEnergy` inside `dsCircleDisk` for every
`0 < τ ≤ dsMinStepBound`.** -/
theorem dsDiskEnergy_two_minimizers {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ dsMinStepBound) :
    let a := coneLift dsCircleEmbed (rayPoint (0 : AddCircle (4 * dsLength)) (τ * dsCircleBook.epsilon))
    a ∈ dsCircleDisk ∧
    ∃ x y : PhysicalCone DoubledSquarePoint, x ≠ y ∧ x ∈ dsCircleDisk ∧ y ∈ dsCircleDisk ∧
      IsMMStep dsDiskEnergy τ a x ∧ IsMMStep dsDiskEnergy τ a y := by
  dsimp only
  let T := dsCircleBook
  let a' := rayPoint (0 : AddCircle (4 * dsLength)) (τ * T.epsilon)
  let z := T.arrivalVector τ
  let x' := rayPoint (↑(0 + z.arg) : AddCircle (4 * dsLength)) ‖z‖
  let y' := rayPoint (↑(0 - z.arg) : AddCircle (4 * dsLength)) ‖z‖
  have hf := T.factors_pos
  have hden : 0 < T.tangentFactor + T.normalFactor + 1 := by linarith only [hf.1, hf.2]
  have ha_rad : radius a' ≤ cos (dsLength / 2) := by
    rw [radius_rayPoint _ (mul_nonneg hτ.le T.epsilon_spec.1.le)]
    have hε := T.epsilon_spec.2.1
    have hτ' : τ * (T.tangentFactor + T.normalFactor + 1) ≤ cos (dsLength / 2) :=
      (le_div_iff₀ hden).mp hτ_le
    nlinarith only [hτ, hε, hf.1, hf.2, hτ']
  have hz_norm : ‖z‖ ≤ τ * (T.tangentFactor + T.normalFactor) := by
    have hcomp := T.arrival_components τ
    -- `‖z‖² = component² + inward²` (orthonormal basis `e_β, e_β^⊥`)
    have hsq : ‖z‖ ^ 2 = (component T.β z) ^ 2 + (T.inward z) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, component, ThetaBook.inward]
      have hsc := sin_sq_add_cos_sq T.β
      nlinarith only [hsc]
    rw [hcomp.1, hcomp.2] at hsq
    have hrhs : 0 ≤ τ * (T.tangentFactor + T.normalFactor) :=
      mul_nonneg hτ.le (by linarith only [hf.1, hf.2])
    nlinarith only [hsq, hrhs, mul_nonneg (mul_nonneg hτ.le hf.1.le) (mul_nonneg hτ.le hf.2.le),
      norm_nonneg z]
  have hz_rad : ‖z‖ ≤ cos (dsLength / 2) := by
    have hτ' : τ * (T.tangentFactor + T.normalFactor + 1) ≤ cos (dsLength / 2) :=
      (le_div_iff₀ hden).mp hτ_le
    nlinarith only [hz_norm, hτ, hτ']
  have hmem_ball : ∀ q : PhysicalCone (AddCircle (4 * dsLength)), radius q ≤ cos (dsLength / 2) →
      coneLift dsCircleEmbed q ∈ dsCircleDisk := by
    intro q hq
    refine ⟨closedBall_subset_doubledSquareComplex ?_, q, rfl⟩
    rw [Metric.mem_closedBall, dist_apex_right]
    have hrad_eq : radius (coneLift dsCircleEmbed q) = radius q := by
      rcases eq_apex_or_rayPoint q with rfl | ⟨u, r, hr, rfl⟩
      · rfl
      · rw [coneLift_ray _ _ hr.le, radius_rayPoint _ hr.le, radius_rayPoint _ hr.le]
    rwa [hrad_eq]
  have ha_mem : coneLift dsCircleEmbed a' ∈ dsCircleDisk := hmem_ball a' ha_rad
  have hx_mem : coneLift dsCircleEmbed x' ∈ dsCircleDisk :=
    hmem_ball x' (by simpa [x', radius_rayPoint _ (norm_nonneg z)] using hz_rad)
  have hy_mem : coneLift dsCircleEmbed y' ∈ dsCircleDisk :=
    hmem_ball y' (by simpa [y', radius_rayPoint _ (norm_nonneg z)] using hz_rad)
  -- Reproduce the exact two-minimizer certificate from `T.cycle_two_minimizers` directly for `x', y'`!
  have hs := arg_mem_of_mem_closedSector T.positive (T.arrival_mem hτ.le)
  let f := coneLift (T.lowEmbedding dsCircleBook_period 0)
  have hx_f : f x' = T.arrivalPoint T.firstPage τ :=
    (coneLift_ray _ _ (norm_nonneg z)).trans
      (congrArg (fun u ↦ rayPoint u ‖z‖) (T.lowEmbedding_plus dsCircleBook_period 0 hs))
  have hy_f : f y' = T.arrivalPoint T.observerPage τ :=
    (coneLift_ray _ _ (norm_nonneg z)).trans
      (congrArg (fun u ↦ rayPoint u ‖z‖) (T.lowEmbedding_minus dsCircleBook_period 0 hs))
  have ha_f : f a' = T.anchor (τ * T.epsilon) :=
    (coneLift_ray _ _ (mul_nonneg hτ.le T.epsilon_spec.1.le)).trans
      (congrArg (fun u ↦ rayPoint u (τ * T.epsilon)) (T.lowEmbedding_initial dsCircleBook_period 0))
  have hstep_circle : ∀ p : PhysicalCone (AddCircle (4 * dsLength)),
      IsMMStep (fun q ↦ (T.energy q : EReal)) τ (f a') (f p) →
      IsMMStep (fun q ↦ (T.cycleEnergy dsCircleBook_period 0 q : EReal)) τ a' p := by
    intro p hp q
    simpa only [mmFunctional, f, (T.lowCone_isometry dsCircleBook_period 0).dist_eq,
      ThetaBook.cycleEnergy] using hp (f q)
  have hx_step' : IsMMStep (fun q ↦ (T.cycleEnergy dsCircleBook_period 0 q : EReal)) τ a' x' :=
    hstep_circle x' (by rw [ha_f, hx_f]; exact T.arrival_exact (by change 0 < 2; decide) hτ)
  have hy_step' : IsMMStep (fun q ↦ (T.cycleEnergy dsCircleBook_period 0 q : EReal)) τ a' y' :=
    hstep_circle y' (by rw [ha_f, hy_f]; exact T.arrival_exact (by change 1 < 2; decide) hτ)
  have hne' : x' ≠ y' := by
    intro he
    have hij : T.firstPage ≠ T.observerPage := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    exact (T.chartPoint_ne_of_pages hij (mul_pos hτ T.epsilon_spec.1) hτ)
      (hx_f.symm.trans ((congrArg f he).trans hy_f))
  have hlift_step : ∀ {p' : PhysicalCone (AddCircle (4 * dsLength))},
      coneLift dsCircleEmbed p' ∈ dsCircleDisk →
      IsMMStep (fun q ↦ (T.cycleEnergy dsCircleBook_period 0 q : EReal)) τ a' p' →
      IsMMStep dsDiskEnergy τ (coneLift dsCircleEmbed a') (coneLift dsCircleEmbed p') := by
    intro p' hp_mem hstep q
    by_cases hqm : q ∈ dsCircleDisk
    · obtain ⟨q', rfl⟩ := hqm.2
      have hle := hstep q'
      simpa only [mmFunctional, dsDiskEnergy, ite_eq_left hp_mem, ite_eq_left hqm,
        dsFold_coneLift_leftInv, dsCircleCone_isometry.dist_eq] using hle
    · simp only [mmFunctional, dsDiskEnergy, ite_eq_right hqm, EReal.top_add_coe]
      exact le_top
  refine ⟨ha_mem, coneLift dsCircleEmbed x', coneLift dsCircleEmbed y',
    dsCircleCone_isometry.injective.ne hne', hx_mem, hy_mem,
    hlift_step hx_mem hx_step', hlift_step hy_mem hy_step'⟩

/-- **Proposition (*The doubled square*, Part 2 — compact subtype form):**
`dsComplexDiskEnergy` on the compact triangular complex `doubledSquareComplex` is proper,
lower semicontinuous, weakly geodesically convex (`λ = 0`), supported on the isometric circle
disk `dsCircleDisk`, and for every fixed modulus `ν : ℝ` and every step-size interval `I`
containing arbitrarily small positive step sizes, two distinct exact proximal minimizers rule
out `JointComparisonOn` at `ν`. -/
theorem dsComplexDiskEnergy_properties :
    NeverBot dsComplexDiskEnergy ∧
    (⟨apex, apex_mem_doubledSquareComplex⟩ : doubledSquareComplex) ∈ dom dsComplexDiskEnergy ∧
    (∀ z : doubledSquareComplex, z ∈ dom dsComplexDiskEnergy ↔ z.1 ∈ dsCircleDisk) ∧
    LowerSemicontinuous dsComplexDiskEnergy ∧
    MSConvex dsComplexDiskEnergy 0 ∧
    (∀ τ : ℝ, 0 < τ → τ ≤ dsMinStepBound →
      ∃ a x y : doubledSquareComplex, x ≠ y ∧
        IsMMStep dsComplexDiskEnergy τ a x ∧ IsMMStep dsComplexDiskEnergy τ a y) ∧
    (∀ (ν : ℝ) (I : Set ℝ), (∀ δ > 0, ∃ τ ∈ I, 0 < τ ∧ τ < δ) →
      ∃ a x y : doubledSquareComplex, x ≠ y ∧
        a ∈ dom dsComplexDiskEnergy ∧ x ∈ dom dsComplexDiskEnergy ∧ y ∈ dom dsComplexDiskEnergy ∧
        ¬JointComparisonOn dsComplexDiskEnergy ν I a x y) := by
  have hbot : NeverBot dsComplexDiskEnergy := fun z ↦ dsDiskEnergy_neverBot z.1
  have hdom : ∀ z : doubledSquareComplex, z ∈ dom dsComplexDiskEnergy ↔ z.1 ∈ dsCircleDisk := by
    intro z; change z.1 ∈ dom dsDiskEnergy ↔ _; rw [dsDiskEnergy_dom]
  have hap : (⟨apex, apex_mem_doubledSquareComplex⟩ : doubledSquareComplex) ∈ dom dsComplexDiskEnergy :=
    (hdom _).mpr apex_mem_dsCircleDisk
  have hlsc : LowerSemicontinuous dsComplexDiskEnergy :=
    dsDiskEnergy_lsc.comp continuous_subtype_val
  have hconv : MSConvex dsComplexDiskEnergy 0 := by
    intro x hx y hy
    have hx_d : x.1 ∈ dom dsDiskEnergy := hx
    have hy_d : y.1 ∈ dom dsDiskEnergy := hy
    obtain ⟨γ, hγ, hγ_cv⟩ := dsDiskEnergy_msConvex x.1 hx_d y.1 hy_d
    have hγ0_d : γ 0 ∈ dom dsDiskEnergy := hγ.2.1.symm ▸ hx_d
    have hγ1_d : γ 1 ∈ dom dsDiskEnergy := hγ.2.2.symm ▸ hy_d
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ doubledSquareComplex := by
      intro t ht
      have hcv := hγ_cv hγ0_d hγ1_d t ht
      have hlt : dsDiskEnergy (γ t) < ⊤ := lt_of_le_of_lt hcv (EReal.coe_lt_top _)
      have hdom_t : γ t ∈ dom dsDiskEnergy := hlt
      rw [dsDiskEnergy_dom] at hdom_t
      exact hdom_t.1
    refine ⟨fun t ↦ if h : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hmem t h⟩ else x,
      ⟨⟨fun s hs t ht ↦ by
        simp only [hs, ht, dite_true, show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩,
          show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩]
        exact hγ.1.dist_eq s hs t ht⟩,
        by simp only [show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩, dite_true]; exact Subtype.ext hγ.2.1,
        by simp only [show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩, dite_true]; exact Subtype.ext hγ.2.2⟩,
      fun _ _ t ht ↦ ?_⟩
    simp only [ht, dite_true, show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩,
      show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩]
    exact hγ_cv hγ0_d hγ1_d t ht
  have htwo : ∀ τ : ℝ, 0 < τ → τ ≤ dsMinStepBound →
      ∃ a x y : doubledSquareComplex, x ≠ y ∧
        a ∈ dom dsComplexDiskEnergy ∧ x ∈ dom dsComplexDiskEnergy ∧ y ∈ dom dsComplexDiskEnergy ∧
        IsMMStep dsComplexDiskEnergy τ a x ∧ IsMMStep dsComplexDiskEnergy τ a y := by
    intro τ hτ hτ_le
    obtain ⟨ha_mem, x, y, hne, hx_mem, hy_mem, hx_step, hy_step⟩ := dsDiskEnergy_two_minimizers hτ hτ_le
    refine ⟨⟨_, ha_mem.1⟩, ⟨x, hx_mem.1⟩, ⟨y, hy_mem.1⟩, fun h ↦ hne (congrArg Subtype.val h),
      (hdom _).mpr ha_mem, (hdom _).mpr hx_mem, (hdom _).mpr hy_mem,
      fun q ↦ hx_step q.1, fun q ↦ hy_step q.1⟩
  refine ⟨hbot, hap, hdom, hlsc, hconv,
    fun τ hτ hτ_le ↦ by
      obtain ⟨a, x, y, hne, _, _, _, hx, hy⟩ := htwo τ hτ hτ_le
      exact ⟨a, x, y, hne, hx, hy⟩,
    fun ν I hI ↦ ?_⟩
  set δ := min dsMinStepBound (1 / (max 0 (-ν) + 1))
  have hδ : 0 < δ := lt_min dsMinStepBound_pos (div_pos one_pos (by linarith only [le_max_left (0 : ℝ) (-ν)]))
  obtain ⟨τ, hτI, hτ_pos, hτ_lt⟩ := hI δ hδ
  have hτ_le : τ ≤ dsMinStepBound := (lt_of_lt_of_le hτ_lt (min_le_left _ _)).le
  have hτ_mod : 0 < 1 / τ + ν := by
    have h1 : τ < 1 / (max 0 (-ν) + 1) := lt_of_lt_of_le hτ_lt (min_le_right _ _)
    have hden : 0 < max 0 (-ν) + 1 := by linarith only [le_max_left (0 : ℝ) (-ν)]
    have h2 : max 0 (-ν) + 1 < 1 / τ := (lt_div_iff₀ hτ_pos).mpr ((lt_div_iff₀ hden).mp h1 |> fun h ↦ by linarith only [h])
    linarith only [h2, le_max_right (0 : ℝ) (-ν)]
  obtain ⟨a, x, y, hne, ha, hx, hy, hx_step, hy_step⟩ := htwo τ hτ_pos hτ_le
  exact ⟨a, x, y, hne, ha, hx, hy,
    not_jointComparisonOn_of_two_minimizers hbot hx hy hτI hτ_mod hne hx_step hy_step⟩

/-- **Combined Proposition (*The doubled square*, `graph-links.tex:192–194`):**
Bundles both the positive AGS joint-comparison theorem for every everywhere-finite lsc weakly
`λ`-convex energy on `doubledSquareComplex` and the negative circle-disk counterexample ruling
out AGS at every fixed modulus `ν : ℝ`. -/
theorem doubledSquare_proposition :
    (∀ (φ : doubledSquareComplex → ℝ) (lam : ℝ),
      LowerSemicontinuous (fun y : doubledSquareComplex ↦ (φ y : EReal)) →
      MSConvex (fun y : doubledSquareComplex ↦ (φ y : EReal)) lam →
      ∀ a x w : doubledSquareComplex,
        JointComparisonOn (fun y : doubledSquareComplex ↦ (φ y : EReal)) lam
          {τ : ℝ | 0 < τ ∧ 0 < 1 / τ + lam} a x w) ∧
    (∃ φ : doubledSquareComplex → EReal,
      NeverBot φ ∧ (⟨apex, apex_mem_doubledSquareComplex⟩ : doubledSquareComplex) ∈ dom φ ∧
      (∀ z : doubledSquareComplex, z ∈ dom φ ↔ z.1 ∈ dsCircleDisk) ∧
      LowerSemicontinuous φ ∧ MSConvex φ 0 ∧
      (∀ τ : ℝ, 0 < τ → τ ≤ dsMinStepBound →
        ∃ a x y : doubledSquareComplex, x ≠ y ∧ IsMMStep φ τ a x ∧ IsMMStep φ τ a y) ∧
      (∀ (ν : ℝ) (I : Set ℝ), (∀ δ > 0, ∃ τ ∈ I, 0 < τ ∧ τ < δ) →
        ∃ a x y : doubledSquareComplex, x ≠ y ∧
          a ∈ dom φ ∧ x ∈ dom φ ∧ y ∈ dom φ ∧ ¬JointComparisonOn φ ν I a x y)) :=
  ⟨fun _ _ hlsc hconv a x w ↦ doubledSquareComplex_everywhereFinite_jointComparison hlsc hconv a x w,
   ⟨dsComplexDiskEnergy, dsComplexDiskEnergy_properties⟩⟩

end CurvatureSign.GraphCone
