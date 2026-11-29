module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.HopfLaxTime
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

/-! The quadratic Hopf–Lax semigroup on a geodesic metric space and the
concatenation and restriction of its minimizing pairs. Author: codex. -/

@[expose] public section

namespace EVIPaper

variable {X : Type*} [PseudoMetricSpace X]

/-- The quadratic action over one time interval. -/
noncomputable def metricHopfLaxAction (t : ℝ) (p q : X) : ℝ := dist p q ^ 2 / (2 * t)

/-- The classical quadratic Hopf–Lax operator on a metric space. -/
noncomputable def metricHopfLax (t : ℝ) (f : X → EReal) (p : X) : EReal :=
  quadraticActionInf f (fun q ↦ dist p q ^ 2) t

theorem metricHopfLax_le_candidate (t : ℝ) (f : X → EReal) (p q : X) :
    metricHopfLax t f p ≤ f q + (metricHopfLaxAction t p q : EReal) := iInf_le _ q

/-- A straight trip costs at most the sum of the costs with an intermediate stop. -/
theorem metricHopfLaxAction_le_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p z q : X) :
    metricHopfLaxAction (s + t) p q ≤ metricHopfLaxAction s z q + metricHopfLaxAction t p z := by
  have hst := add_pos hs ht
  let a := dist p z
  let b := dist z q
  have hsq : dist p q ^ 2 ≤ (a + b) ^ 2 :=
    (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr (dist_triangle p z q)
  have hid : b ^ 2 / (2 * s) + a ^ 2 / (2 * t) - (a + b) ^ 2 / (2 * (s + t)) =
      (s * a - t * b) ^ 2 / (2 * s * t * (s + t)) := by
    field_simp
    ring
  exact (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * (s + t))).trans
    (sub_nonneg.mp (hid ▸ div_nonneg (sq_nonneg _) (by positivity)))

/-- Splitting the distance in proportion to time preserves the quadratic action. -/
theorem metricHopfLaxAction_eq_add_of_split {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {p z q : X}
    (hp : dist p z = (t / (s + t)) * dist p q)
    (hq : dist z q = (1 - t / (s + t)) * dist p q) :
    metricHopfLaxAction (s + t) p q = metricHopfLaxAction s z q + metricHopfLaxAction t p z := by
  have hst := add_pos hs ht
  unfold metricHopfLaxAction
  rw [hp, hq]
  field_simp
  ring

/-- Addition by a finite real shifts an arbitrary extended-real infimum. -/
private theorem iInf_add_ereal_coe {ι : Type*} (g : ι → EReal) (b : ℝ) :
    (⨅ i, g i) + (b : EReal) = ⨅ i, g i + (b : EReal) := by
  have hshift (v w : EReal) : v - (b : EReal) ≤ w ↔ v ≤ w + (b : EReal) :=
    EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  apply le_antisymm
  · exact le_iInf fun i ↦ add_le_add_left (iInf_le g i) _
  · apply (hshift _ _).mp
    exact le_iInf fun i ↦ (hshift _ _).mpr (iInf_le _ i)

/-- The direct evolution is bounded by the iterated evolution on every metric space. -/
theorem metricHopfLax_add_le_iterate {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (f : X → EReal) (p : X) :
    metricHopfLax (s + t) f p ≤ metricHopfLax t (metricHopfLax s f) p := by
  apply le_iInf
  intro z
  change metricHopfLax (s + t) f p ≤
    (⨅ q, f q + (metricHopfLaxAction s z q : EReal)) + (metricHopfLaxAction t p z : EReal)
  rw [iInf_add_ereal_coe]
  refine le_iInf fun q ↦ (metricHopfLax_le_candidate _ f p q).trans ?_
  rw [add_assoc, ← EReal.coe_add]
  exact add_le_add_right (EReal.coe_le_coe_iff.mpr (metricHopfLaxAction_le_add hs ht p z q)) _

/-- Exact distance splitting gives the semigroup law, even for infinite action values
and when the infimum defining the evolved data is unattained. -/
theorem metricHopfLax_semigroup
    (hsplit : ∀ (p q : X) (θ : ℝ), θ ∈ Set.Icc 0 1 →
      ∃ z, dist p z = θ * dist p q ∧ dist z q = (1 - θ) * dist p q)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (f : X → EReal) (p : X) :
    metricHopfLax (s + t) f p = metricHopfLax t (metricHopfLax s f) p := by
  refine le_antisymm (metricHopfLax_add_le_iterate hs ht f p) ?_
  apply le_iInf
  intro q
  have hθ : t / (s + t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.le (add_nonneg hs.le ht.le),
     (div_le_one (add_pos hs ht)).mpr (by linarith)⟩
  obtain ⟨z, hp, hq⟩ := hsplit p q _ hθ
  change metricHopfLax t (metricHopfLax s f) p ≤ f q + (metricHopfLaxAction (s + t) p q : EReal)
  rw [metricHopfLaxAction_eq_add_of_split hs ht hp hq, EReal.coe_add, ← add_assoc]
  exact (metricHopfLax_le_candidate _ (metricHopfLax s f) p z).trans
    (add_le_add_left (metricHopfLax_le_candidate _ f z q) _)

/-- The initial point `q` attains the quadratic Hopf–Lax value at the final point `p`. -/
def IsMetricHopfLaxMinimizer (t : ℝ) (f : X → EReal) (p q : X) : Prop :=
  f q + (metricHopfLaxAction t p q : EReal) = metricHopfLax t f p

/-- Two successive minimizing pairs give a minimizing pair for the full time interval. -/
theorem IsMetricHopfLaxMinimizer.concat
    (hsplit : ∀ (p q : X) (θ : ℝ), θ ∈ Set.Icc 0 1 →
      ∃ z, dist p z = θ * dist p q ∧ dist z q = (1 - θ) * dist p q)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {f : X → EReal} {p z q : X}
    (hfirst : IsMetricHopfLaxMinimizer s f z q)
    (hlast : IsMetricHopfLaxMinimizer t (metricHopfLax s f) p z) :
    IsMetricHopfLaxMinimizer (s + t) f p q := by
  apply le_antisymm _ (metricHopfLax_le_candidate _ f p q)
  have hbound := EReal.coe_le_coe_iff.mpr (metricHopfLaxAction_le_add hs ht p z q)
  calc
    f q + (metricHopfLaxAction (s + t) p q : EReal)
      ≤ f q + ((metricHopfLaxAction s z q + metricHopfLaxAction t p z : ℝ) : EReal) :=
        add_le_add_right hbound _
    _ = (f q + (metricHopfLaxAction s z q : EReal)) + (metricHopfLaxAction t p z : EReal) := by
      rw [EReal.coe_add, add_assoc]
    _ = metricHopfLax t (metricHopfLax s f) p := by rw [hfirst]; exact hlast
    _ = metricHopfLax (s + t) f p := (metricHopfLax_semigroup hsplit hs ht f p).symm

/-- An intermediate point at the prescribed fraction on a minimizing trip gives
minimizers on both subintervals. Only this one distance split is required. -/
theorem IsMetricHopfLaxMinimizer.split {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : X → EReal} {p z q : X} (hmin : IsMetricHopfLaxMinimizer (s + t) f p q)
    (hp : dist p z = (t / (s + t)) * dist p q)
    (hq : dist z q = (1 - t / (s + t)) * dist p q) :
    IsMetricHopfLaxMinimizer s f z q ∧ IsMetricHopfLaxMinimizer t (metricHopfLax s f) p z := by
  have hchain : (f q + (metricHopfLaxAction s z q : EReal)) + (metricHopfLaxAction t p z : EReal) =
      metricHopfLax (s + t) f p := by
    rw [add_assoc, ← EReal.coe_add, ← metricHopfLaxAction_eq_add_of_split hs ht hp hq]
    exact hmin
  have hlast := metricHopfLax_le_candidate t (metricHopfLax s f) p z
  have hfirst := metricHopfLax_le_candidate s f z q
  have hle := metricHopfLax_add_le_iterate hs ht f p
  constructor
  · apply le_antisymm _ hfirst
    exact (EReal.addLECancellable_coe (metricHopfLaxAction t p z)).add_le_add_iff_right.mp
      (hchain.le.trans (hle.trans hlast))
  · apply le_antisymm _ hlast
    exact (add_le_add_left hfirst (metricHopfLaxAction t p z : EReal)).trans (hchain.le.trans hle)

end EVIPaper
