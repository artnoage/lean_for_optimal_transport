/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.Cone

/-! codex, 2026-11-18. LaM19 Definitions 2.5 and 2.26 on identical endpoints. -/

namespace GeodesicDiagonal

open Set EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

/-- The strictly positive speed specified in LaM19 equation (2.5). -/
def PositiveBetween (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧ ∃ c : ℝ, 0 < c ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = c * |t - s|

theorem positive_iff (γ : ℝ → X) (x y : X) :
    PositiveBetween γ x y ↔ IsGeodesicBetween γ x y ∧ x ≠ y := by
  constructor
  · rintro ⟨h₀, h₁, c, hc, hd⟩
    have hspeed : dist (γ 0) (γ 1) = c := by
      simpa using hd 0 zero_mem_unit 1 one_mem_unit
    refine ⟨⟨⟨?_⟩, h₀, h₁⟩, ?_⟩
    · intro s hs t ht
      rw [hspeed, mul_comm]
      exact hd s hs t ht
    · apply dist_pos.mp
      simpa only [← h₀, ← h₁, hspeed] using hc
  · rintro ⟨⟨hγ, h₀, h₁⟩, hxy⟩
    refine ⟨h₀, h₁, dist x y, dist_pos.mpr hxy, ?_⟩
    intro s hs t ht
    simpa only [h₀, h₁, mul_comm] using hγ.dist_eq s hs t ht

/-- Squared distance to an observer, with the quadratic in the source definition. -/
def Compares (K : ℝ) (γ : ℝ → X) (x y p : X) : Prop :=
  ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t => dist p (γ t) ^ 2 - K * dist x y ^ 2 * t ^ 2)

/-- First select a path for the endpoints, then test every observer along that path. -/
def SelectedOn (between : (ℝ → X) → X → X → Prop) (K : ℝ) (A B : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ γ, between γ x y ∧ ∀ p ∈ B, Compares K γ x y p

theorem printed_iff_empty (K : ℝ) (A B : Set X) :
    SelectedOn PositiveBetween K A B ↔ A = ∅ := by
  constructor
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨γ, hγ, _⟩ := h x hx x hx
    exact ((positive_iff γ x x).mp hγ).2 rfl
  · rintro rfl x hx
    exact False.elim hx

theorem constant_compares (K : ℝ) (x p : X) :
    Compares K (fun _ : ℝ => x) x x p := by
  simpa [Compares] using (concaveOn_const (dist p x ^ 2) (convex_Icc (0 : ℝ) 1))

theorem repaired_iff_distinct (K : ℝ) (A B : Set X) :
    SelectedOn IsGeodesicBetween K A B ↔
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      ∃ γ, PositiveBetween γ x y ∧ ∀ p ∈ B, Compares K γ x y p := by
  constructor
  · intro h x hx y hy hxy
    obtain ⟨γ, hγ, hobs⟩ := h x hx y hy
    exact ⟨γ, (positive_iff γ x y).mpr ⟨hγ, hxy⟩, hobs⟩
  · intro h x hx y hy
    by_cases heq : x = y
    · subst y
      exact ⟨fun _ => x, ⟨isGeodesic_const x, rfl, rfl⟩, fun p _ => constant_compares K x p⟩
    · obtain ⟨γ, hγ, hobs⟩ := h x hx y hy heq
      exact ⟨γ, ((positive_iff γ x y).mp hγ).1, hobs⟩

/-- The same convention precludes the printed bijection in Theorem 2.6(1)
    when the base point is fixed and the two positive radii differ. -/
theorem radial_fibres {C : Type*} [MetricSpace C] (cone : MetricCone X C) (x : X) :
    (¬ ∃ γ, PositiveBetween γ x x) ∧
    ∃ γ, PositiveBetween γ (cone.scale 1 x) (cone.scale 2 x) := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact ((positive_iff γ x x).mp hγ).2 rfl
  · refine ⟨_, (positive_iff _ _ _).mpr ⟨cone.isGeodesicBetween_ray x (by norm_num) (by norm_num), ?_⟩⟩
    apply dist_pos.mp
    rw [cone.dist_scale_same x (by norm_num) (by norm_num)]
    norm_num

#print axioms positive_iff
#print axioms printed_iff_empty
#print axioms constant_compares
#print axioms repaired_iff_distinct
#print axioms radial_fibres

end GeodesicDiagonal
