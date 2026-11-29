module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! codex. Endpoint upper bounds for a convex function on the open unit interval. -/

@[expose] public section

namespace EVIPaper

open Filter Set
open scoped Topology

/-- Upper bounds for the two one-sided limits of a convex function give a chord
inequality through the endpoints. The function need only be defined correctly inside. -/
theorem convexOn_le_endpoint_chord {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 1) f)
    {a b : ℝ} (h₀ : ∀ z > a, ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] 0, f r < z)
    (h₁ : ∀ z > b, ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] 1, f r < z)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) : f s ≤ (1-s) * a + s * b := by
  let l := 𝓝[>] (0 : ℝ)
  have he : ∀ᶠ ε in l, ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hL : ∀ᶠ ε in l, ε*s ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [he] with ε hε
    exact ⟨mul_pos hε.1 hs, (mul_lt_of_lt_one_left hs hε.2).trans hs'⟩
  have hR : ∀ᶠ ε in l, 1-ε*(1-s) ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [he] with ε hε
    have hp : 0 < 1-s := sub_pos.mpr hs'
    have hsmall := mul_lt_of_lt_one_left hp hε.2
    have hpos := mul_pos hε.1 hp
    constructor <;> linarith
  have hid : Tendsto (fun ε : ℝ ↦ ε) l (𝓝 0) := nhdsWithin_le_nhds
  have hLt : Tendsto (fun ε : ℝ ↦ ε*s) l (𝓝[Ioo 0 1] 0) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨_, hL⟩
    simpa using hid.mul (tendsto_const_nhds (x := s))
  have hRt : Tendsto (fun ε : ℝ ↦ 1-ε*(1-s)) l (𝓝[Ioo 0 1] 1) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨_, hR⟩
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hid.mul (tendsto_const_nhds (x := 1-s)))
  by_contra! h
  let e := (f s - ((1-s)*a+s*b)) / 2
  have hepos : 0 < e := by dsimp [e]; linarith
  obtain ⟨ε, hεL, hεR, hε₀, hε₁⟩ := (hL.and <| hR.and <|
    (hLt.eventually (h₀ (a+e) (lt_add_of_pos_right _ hepos))).and
    (hRt.eventually (h₁ (b+e) (lt_add_of_pos_right _ hepos)))).exists
  have hc := hf.2 hεL hεR (sub_nonneg.mpr hs'.le) hs.le (sub_add_cancel 1 s)
  simp only [smul_eq_mul] at hc
  rw [show (1-s)*(ε*s)+s*(1-ε*(1-s)) = s by ring] at hc
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hε₀.le (sub_nonneg.mpr hs'.le))
    (mul_le_mul_of_nonneg_left hε₁.le hs.le)
  dsimp [e] at hbound
  nlinarith

end EVIPaper
