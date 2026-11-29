module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalCost
public import EVIPaper.Found.G.Planar

/-! Author: codex. The concrete physical cone is a metric space.
The triangle proof compares three rays in the Euclidean plane, clipping their
combined angle at π. Completeness, separability, and the Borel identification
with the already-defined measurable space are separate obligations. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Sec2 Sec3

/-- Euclidean distance between two rays making angle θ. -/
noncomputable def angularDist (r s θ : ℝ) : ℝ := dist (polar θ r) (polar 0 s)

theorem angularDist_nonneg (r s θ : ℝ) : 0 ≤ angularDist r s θ := dist_nonneg

theorem angularDist_sq (r s θ : ℝ) :
    angularDist r s θ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ := by
  simp only [angularDist, dist_polar_sq, sub_zero]

/-- Ray distance is increasing in the angle on [0,π]. -/
theorem angularDist_mono {r s α β : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hα : 0 ≤ α) (hβ : β ≤ Real.pi) (hαβ : α ≤ β) :
    angularDist r s α ≤ angularDist r s β := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hα hβ hαβ
  have hm := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 2 * r * s from mul_nonneg (mul_nonneg (by norm_num) hr) hs)
  have hsq : angularDist r s α ^ 2 ≤ angularDist r s β ^ 2 := by
    rw [angularDist_sq, angularDist_sq]
    linarith
  simpa only [Real.sqrt_sq (angularDist_nonneg _ _ _)] using Real.sqrt_le_sqrt hsq

/-- Three admissible angles give the cone triangle inequality by planar comparison. -/
theorem angularDist_triangle {r s t α β γ : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hα : α ∈ Set.Icc 0 Real.pi) (hβ : β ∈ Set.Icc 0 Real.pi)
    (hγ : γ ∈ Set.Icc 0 Real.pi) (htriangle : γ ≤ α + β) :
    angularDist r t γ ≤ angularDist r s α + angularDist s t β := by
  let δ := min β (Real.pi - α)
  have hδ : 0 ≤ δ := le_min hβ.1 (sub_nonneg.mpr hα.2)
  have hδβ : δ ≤ β := min_le_left _ _
  have hsum : α + δ ≤ Real.pi := by dsimp [δ]; linarith [min_le_right β (Real.pi - α)]
  have hγsum : γ ≤ α + δ := by
    dsimp [δ]
    rw [add_min, add_sub_cancel]
    exact le_min htriangle hγ.2
  have hchord : angularDist r t (α + δ) = dist (polar α r) (polar (-δ) t) := by
    apply eq_of_sq_eq_sq (angularDist_nonneg _ _ _) dist_nonneg
    simp only [angularDist_sq, dist_polar_sq, sub_neg_eq_add]
  have hright : dist (polar 0 s) (polar (-δ) t) = angularDist s t δ := by
    apply eq_of_sq_eq_sq dist_nonneg (angularDist_nonneg _ _ _)
    simp only [dist_polar_sq, angularDist_sq, zero_sub, neg_neg]
  calc
    angularDist r t γ ≤ angularDist r t (α + δ) :=
      angularDist_mono hr ht hγ.1 hsum hγsum
    _ = dist (polar α r) (polar (-δ) t) := hchord
    _ ≤ angularDist r s α + angularDist s t δ := by
      simpa only [angularDist, hright] using dist_triangle (polar α r) (polar 0 s) (polar (-δ) t)
    _ ≤ angularDist r s α + angularDist s t β :=
      add_le_add le_rfl (angularDist_mono hs ht hδ hβ.2 hδβ)

variable {X : Type*}

/-- Physical cone distance, defined from the nonnegative concrete squared cost. -/
noncomputable def coneDist [Dist X] (p q : PhysicalCone X) : ℝ := Real.sqrt (costSq p q)

theorem coneDist_nonneg [Dist X] (p q : PhysicalCone X) : 0 ≤ coneDist p q :=
  Real.sqrt_nonneg _

theorem coneDist_sq [Dist X] (p q : PhysicalCone X) : coneDist p q ^ 2 = costSq p q :=
  Real.sq_sqrt (costSq_nonneg p q)

@[simp] theorem coneDist_apex_left [Dist X] (p : PhysicalCone X) :
    coneDist apex p = radius p := by
  rw [coneDist, costSq_apex_left, Real.sqrt_sq (radius_nonneg p)]

@[simp] theorem coneDist_apex_right [Dist X] (p : PhysicalCone X) :
    coneDist p apex = radius p := by
  rw [coneDist, costSq_apex_right, Real.sqrt_sq (radius_nonneg p)]

theorem coneDist_comm [PseudoMetricSpace X] (p q : PhysicalCone X) :
    coneDist p q = coneDist q p := by rw [coneDist, coneDist, costSq_comm]

@[simp] theorem coneDist_self [PseudoMetricSpace X] (p : PhysicalCone X) : coneDist p p = 0 := by
  rcases p with ⟨u | p⟩
  · simp [coneDist, costSq, radius]
  · have h : costSq (positive p) (positive p) = 0 := by
      simp only [costSq, positive, Sum.elim_inr, dist_self,
        min_eq_left Real.pi_pos.le, Real.cos_zero]
      ring
    change Real.sqrt (costSq (positive p) (positive p)) = 0
    rw [h, Real.sqrt_zero]

/-- A base coordinate for a proof with a chosen base point. The definition of the
cone and its distance do not require such a choice. -/
def baseWithDefault (x : X) (p : PhysicalCone X) : X := p.raw.elim (fun _ ↦ x) Prod.fst

theorem coneDist_eq_angularDist [PseudoMetricSpace X] (x : X) (p q : PhysicalCone X) :
    coneDist p q = angularDist (radius p) (radius q)
      (min (dist (baseWithDefault x p) (baseWithDefault x q)) Real.pi) := by
  apply eq_of_sq_eq_sq (coneDist_nonneg _ _) (angularDist_nonneg _ _ _)
  rw [coneDist_sq, angularDist_sq]
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩ <;>
    simp [costSq, radius, baseWithDefault]

theorem truncated_angle_triangle [PseudoMetricSpace X] (x y z : X) :
    min (dist x z) Real.pi ≤ min (dist x y) Real.pi + min (dist y z) Real.pi := by
  by_cases hxy : dist x y ≤ Real.pi
  · by_cases hyz : dist y z ≤ Real.pi
    · rw [min_eq_left hxy, min_eq_left hyz]
      exact (min_le_left _ _).trans (dist_triangle x y z)
    · rw [min_eq_right (le_of_not_ge hyz)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min dist_nonneg Real.pi_pos.le))
  · rw [min_eq_right (le_of_not_ge hxy)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min dist_nonneg Real.pi_pos.le))

theorem coneDist_triangle_of_base [PseudoMetricSpace X] (x : X) (p q r : PhysicalCone X) :
    coneDist p r ≤ coneDist p q + coneDist q r := by
  rw [coneDist_eq_angularDist x p r, coneDist_eq_angularDist x p q,
    coneDist_eq_angularDist x q r]
  exact angularDist_triangle (radius_nonneg p) (radius_nonneg q) (radius_nonneg r)
    ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩
    ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩
    ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩
    (truncated_angle_triangle _ _ _)

theorem coneDist_triangle [PseudoMetricSpace X] (p q r : PhysicalCone X) :
    coneDist p r ≤ coneDist p q + coneDist q r := by
  by_cases h : Nonempty X
  · exact coneDist_triangle_of_base (Classical.choice h) p q r
  · have heq : ∀ z : PhysicalCone X, z = apex := by
      rintro ⟨u | ⟨x, s⟩⟩
      · cases u; rfl
      · exact (h ⟨x⟩).elim
    simp [heq]

/-- Positive radii are separated by the planar polar representation; the apex
is separated by its zero radius. -/
theorem eq_of_coneDist_eq_zero [MetricSpace X] {p q : PhysicalCone X}
    (h : coneDist p q = 0) : p = q := by
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩
  · cases u; cases v; rfl
  · cases u
    change coneDist apex (positive q) = 0 at h
    have hq : (q.2 : ℝ) = 0 := by simpa only [coneDist_apex_left, radius_positive] using h
    exact (q.2.2.ne' hq).elim
  · cases v
    change coneDist (positive p) apex = 0 at h
    have hp : (p.2 : ℝ) = 0 := by simpa only [coneDist_apex_right, radius_positive] using h
    exact (p.2.2.ne' hp).elim
  · change coneDist (positive p) (positive q) = 0 at h
    have ha : angularDist p.2 q.2 (min (dist p.1 q.1) Real.pi) = 0 := by
      simpa only [radius, baseWithDefault, positive, Sum.elim_inr] using
        (coneDist_eq_angularDist p.1 (positive p) (positive q)).symm.trans h
    have hpolar : polar (min (dist p.1 q.1) Real.pi) p.2 = polar 0 q.2 := dist_eq_zero.mp ha
    have hr : (p.2 : ℝ) = q.2 := by
      simpa only [norm_polar _ p.2.2.le, norm_polar _ q.2.2.le] using congrArg norm hpolar
    have hangle : min (dist p.1 q.1) Real.pi = 0 := by
      have hh := congrArg Complex.arg hpolar
      simpa only [arg_polar p.2.2 (le_min dist_nonneg Real.pi_pos.le) (min_le_right _ _),
        arg_polar q.2.2 le_rfl Real.pi_pos.le] using hh
    have hd : dist p.1 q.1 = 0 := by
      by_contra hne
      have hpos := lt_min (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) Real.pi_pos
      linarith
    change positive p = positive q
    exact congrArg positive (Prod.ext (dist_eq_zero.mp hd) (Subtype.ext hr))

/-- The actual physical-cone metric. No HK metric or measure-level literature
interface is used. Its induced Borel space is not identified here. -/
noncomputable instance [MetricSpace X] : MetricSpace (PhysicalCone X) where
  dist := coneDist
  dist_self := coneDist_self
  dist_comm := coneDist_comm
  dist_triangle := coneDist_triangle
  eq_of_dist_eq_zero := eq_of_coneDist_eq_zero

theorem dist_eq_coneDist [MetricSpace X] (p q : PhysicalCone X) : dist p q = coneDist p q := rfl

theorem dist_sq [MetricSpace X] (p q : PhysicalCone X) : dist p q ^ 2 = costSq p q :=
  coneDist_sq p q

@[simp] theorem dist_apex_left [MetricSpace X] (p : PhysicalCone X) : dist apex p = radius p :=
  coneDist_apex_left p

@[simp] theorem dist_apex_right [MetricSpace X] (p : PhysicalCone X) : dist p apex = radius p :=
  coneDist_apex_right p

open scoped ENNReal in
theorem cost_eq_ofReal_dist_sq [MetricSpace X] (p q : PhysicalCone X) :
    cost p q = ENNReal.ofReal (dist p q ^ 2) := by rw [dist_sq]; rfl

/-- The angular cutoff includes equality at π. -/
theorem dist_positive_of_pi_le [MetricSpace X] (p q : X × Set.Ioi (0 : ℝ))
    (h : Real.pi ≤ dist p.1 q.1) : dist (positive p) (positive q) = p.2.1 + q.2.1 := by
  apply eq_of_sq_eq_sq dist_nonneg (add_nonneg p.2.2.le q.2.2.le)
  rw [dist_sq]
  simp only [costSq, positive, Sum.elim_inr, min_eq_right h, Real.cos_pi]
  ring

/-- The ray over one base point has its usual radial distance. -/
theorem dist_positive_same_base [MetricSpace X] (x : X) (r s : Set.Ioi (0 : ℝ)) :
    dist (positive (x, r)) (positive (x, s)) = |(r : ℝ) - s| := by
  apply eq_of_sq_eq_sq dist_nonneg (abs_nonneg _)
  rw [dist_sq, sq_abs]
  simp only [costSq, positive, Sum.elim_inr, dist_self,
    min_eq_left Real.pi_pos.le, Real.cos_zero]
  ring

theorem continuous_radius [MetricSpace X] : Continuous (radius : PhysicalCone X → ℝ) := by
  simpa only [dist_apex_right] using
    (show Continuous (fun p : PhysicalCone X ↦ dist p apex) from
      continuous_id.dist continuous_const)

end EVIPaper.PhysicalCone
