module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Geometry
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-! codex. The Euclidean law-of-cosines convention for the upper angle in
Laschos–Mielke, Definition 2.11, with both positive times varying independently. -/

@[expose] public section

namespace EVIPaper.Sec5

open Sec2 Filter Set Real
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- Euclidean comparison cosine for two paths starting at the same point.
The angle results below use times at which both distances from the origin are positive. -/
noncomputable def comparisonCosine (γ η : ℝ → X) (p : ℝ × ℝ) : ℝ :=
  (dist (γ 0) (γ p.1) ^ 2 + dist (η 0) (η p.2) ^ 2 - dist (γ p.1) (η p.2) ^ 2) /
    (2 * dist (γ 0) (γ p.1) * dist (η 0) (η p.2))

/-- The speed form of the Euclidean comparison cosine at all positive times through 1. -/
theorem comparisonCosine_eq_speed_formula {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    comparisonCosine γ η (s, t) =
      (dist (γ 0) (γ 1) ^ 2 * s ^ 2 + dist (η 0) (η 1) ^ 2 * t ^ 2 - dist (γ s) (η t) ^ 2) /
        (2 * dist (γ 0) (γ 1) * dist (η 0) (η 1) * s * t) := by
  unfold comparisonCosine
  change (_ + _ - dist (γ s) (η t) ^ 2) / (2 * dist (γ 0) (γ s) * dist (η 0) (η t)) = _
  rw [hγ.dist_zero_left ⟨hs.1.le, hs.2⟩, hη.dist_zero_left ⟨ht.1.le, ht.2⟩]
  congr 1 <;> ring

/-- Normalization by the two constant speeds agrees with comparison cosines on the
entire positive product filter. -/
theorem comparisonCosine_eventuallyEq {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η) :
    comparisonCosine γ η =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)]
      fun p ↦ Theta γ η p.1 p.2 / (dist (γ 0) (γ 1) * dist (η 0) (η 1)) := by
  apply eventually_dbl_mem.mono
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  change comparisonCosine γ η (s, t) = Theta γ η s t / _
  rw [comparisonCosine_eq_speed_formula hγ hη hs ht]
  unfold Theta
  rw [hγ.dist_zero_left ⟨hs.1.le, hs.2⟩, hη.dist_zero_left ⟨ht.1.le, ht.2⟩, div_div]
  congr 1 <;> ring

/-- Boundedness by one on all sufficiently small rectangles. -/
theorem eventually_comparisonCosine_mem {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (h₀ : γ 0 = η 0) (ha : 0 < dist (γ 0) (γ 1)) (hb : 0 < dist (η 0) (η 1)) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), comparisonCosine γ η p ∈ Icc (-1 : ℝ) 1 := by
  filter_upwards [comparisonCosine_eventuallyEq hγ hη, eventually_dbl_mem] with p he hp
  change -1 ≤ comparisonCosine γ η p ∧ comparisonCosine γ η p ≤ 1
  rw [he, ← abs_le, abs_div, abs_of_pos (mul_pos ha hb), div_le_iff₀ (mul_pos ha hb), one_mul]
  exact abs_Theta_le hγ hη h₀ hp.1 hp.2

/-- The infimum limit of the comparison cosines gives the normalized up-product. -/
theorem liminf_comparisonCosine_eq {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (h₀ : γ 0 = η 0) (ha : 0 < dist (γ 0) (γ 1)) (hb : 0 < dist (η 0) (η 1)) :
    liminf (comparisonCosine γ η) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) =
      upProd γ η / (dist (γ 0) (γ 1) * dist (η 0) (η 1)) := by
  rw [liminf_congr (comparisonCosine_eventuallyEq hγ hη)]
  have hm : Monotone fun z : ℝ ↦ z / (dist (γ 0) (γ 1) * dist (η 0) (η 1)) :=
    fun _ _ h ↦ div_le_div_of_nonneg_right h (mul_pos ha hb).le
  exact (hm.map_liminf_of_continuousAt _ (continuous_id.div_const _).continuousAt
    (isBoundedUnder_Theta_le hγ hη h₀).isCoboundedUnder_ge (isBoundedUnder_Theta_ge hγ hη h₀)).symm

/-- The cosine of the Section 5 upper angle is the least comparison-cosine cluster value. -/
theorem isLeast_comparisonCosine_clusterPt {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (h₀ : γ 0 = η 0) (ha : 0 < dist (γ 0) (γ 1)) (hb : 0 < dist (η 0) (η 1)) :
    IsLeast {z | MapClusterPt z (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (comparisonCosine γ η)}
      (cos (upAngle γ η)) := by
  have hmem := eventually_comparisonCosine_mem hγ hη h₀ ha hb
  have hlim := liminf_comparisonCosine_eq hγ hη h₀ ha hb
  rw [upProd_eq_cos_upAngle hγ hη h₀ ha hb, mul_div_cancel_left₀ _ (mul_pos ha hb).ne'] at hlim
  rw [← hlim]
  exact isLeast_mapClusterPt_liminf
    (isBoundedUnder_of_eventually_le (a := (1 : ℝ)) (hmem.mono fun _ hp ↦ hp.2)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (a := (-1 : ℝ)) (hmem.mono fun _ hp ↦ hp.1))

/-- The accumulation set in Laschos–Mielke: each element is approached along a
sequence of strictly positive pairs of times, with both coordinates tending to zero. -/
def comparisonCosineAccumulation (γ η : ℝ → X) : Set ℝ :=
  {z | z ∈ Icc (-1 : ℝ) 1 ∧ ∃ p : ℕ → ℝ × ℝ, (∀ n, 0 < (p n).1 ∧ 0 < (p n).2) ∧
    Tendsto p atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ∧
    Tendsto (comparisonCosine γ η ∘ p) atTop (𝓝 z)}

/-- The sequential definition of the accumulation set agrees with the product-filter one. -/
theorem mem_comparisonCosineAccumulation_iff {γ η : ℝ → X} (hγ : IsGeodesic γ)
    (hη : IsGeodesic η) (h₀ : γ 0 = η 0) (ha : 0 < dist (γ 0) (γ 1))
    (hb : 0 < dist (η 0) (η 1)) {z : ℝ} :
    z ∈ comparisonCosineAccumulation γ η ↔
      MapClusterPt z (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (comparisonCosine γ η) := by
  constructor
  · rintro ⟨_, p, _, hp, hz⟩
    exact hz.mapClusterPt.of_comp hp
  · intro hz
    obtain ⟨p, hval, hp⟩ := hz.exists_seq_tendsto
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually eventually_dbl_mem)
    refine ⟨isClosed_Icc.mem_of_mapClusterPt hz (eventually_comparisonCosine_mem hγ hη h₀ ha hb),
      fun n ↦ p (n + N), ?_, hp.comp (tendsto_add_atTop_nat N), hval.comp (tendsto_add_atTop_nat N)⟩
    intro n
    exact ⟨(hN (n + N) (Nat.le_add_left N n)).1.1, (hN (n + N) (Nat.le_add_left N n)).2.1⟩

/-- The arccosine of the infimum of the paper's accumulation set is the Section 5 upper angle. -/
theorem upAngle_eq_arccos_sInf_comparisonCosineAccumulation {γ η : ℝ → X} (hγ : IsGeodesic γ)
    (hη : IsGeodesic η) (h₀ : γ 0 = η 0) (ha : 0 < dist (γ 0) (γ 1))
    (hb : 0 < dist (η 0) (η 1)) :
    upAngle γ η = arccos (sInf (comparisonCosineAccumulation γ η)) := by
  have he : comparisonCosineAccumulation γ η =
      {z | MapClusterPt z (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (comparisonCosine γ η)} :=
    Set.ext fun _ ↦ mem_comparisonCosineAccumulation_iff hγ hη h₀ ha hb
  rw [he, (isLeast_comparisonCosine_clusterPt hγ hη h₀ ha hb).csInf_eq,
    arccos_cos (upAngle_mem γ η).1 (upAngle_mem γ η).2]

/-- The upper comparison-angle limit in the first formula of Definition 2.11. -/
theorem limsup_comparisonAngle_eq {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (h₀ : γ 0 = η 0) (ha : 0 < dist (γ 0) (γ 1)) (hb : 0 < dist (η 0) (η 1)) :
    limsup (arccos ∘ comparisonCosine γ η) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) = upAngle γ η := by
  have hmem := eventually_comparisonCosine_mem hγ hη h₀ ha hb
  rw [← antitone_arccos.map_liminf_of_continuousAt _ continuous_arccos.continuousAt
    (isBoundedUnder_of_eventually_le (a := (1 : ℝ)) (hmem.mono fun _ hp ↦ hp.2)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (a := (-1 : ℝ)) (hmem.mono fun _ hp ↦ hp.1)),
    liminf_comparisonCosine_eq hγ hη h₀ ha hb]
  rfl

/-- Multiplying each positive time by its own positive constant preserves the whole
product filter, even when the ratio of the two times is unbounded. -/
theorem map_positive_times {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    map (fun p : ℝ × ℝ ↦ (a * p.1, b * p.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) =
      𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) := by
  have hscale (c : ℝ) (hc : 0 < c) : map (c * ·) (𝓝[>] (0 : ℝ)) = 𝓝[>] (0 : ℝ) := by
    calc
      _ = map (c * ·) (comap (c * ·) (𝓝[>] (0 : ℝ))) := by rw [comap_mulLeft_nhdsGT_zero hc]
      _ = _ := map_comap_of_surjective (mul_left_surjective₀ hc.ne') _
  rw [← prod_map_map_eq, hscale a ha, hscale b hb]

/-- Positive rescaling of the two path parameters preserves the comparison-cosine liminf. -/
theorem liminf_comparisonCosine_reparam (γ η : ℝ → X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    liminf (comparisonCosine (fun s ↦ γ (a * s)) (fun t ↦ η (b * t)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) =
    liminf (comparisonCosine γ η) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
  have e : comparisonCosine (fun s ↦ γ (a * s)) (fun t ↦ η (b * t)) =
      comparisonCosine γ η ∘ (fun p : ℝ × ℝ ↦ (a * p.1, b * p.2)) := by
    funext p
    simp [comparisonCosine]
  rw [e, liminf_comp, map_positive_times ha hb]

end EVIPaper.Sec5
