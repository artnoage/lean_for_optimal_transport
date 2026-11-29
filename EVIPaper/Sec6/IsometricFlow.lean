module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.IsometricEVI
public import EVIPaper.Sec6.EVILimits

/-! codex. Restriction of EVI solutions and transport of flows, following antigravity §136. -/

@[expose] public section

namespace EVIPaper.Sec6

open Set MeasureTheory EVIPaper.Sec2

section Solutions

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The raw EVI depends on the energy only at the observer and along the observed interval. -/
theorem eviInequality_congr_energy {φ ψ : X → EReal} {lam : ℝ} {u : ℝ → X} {w : X} {a b : ℝ}
    (hw : φ w = ψ w) (hu : ∀ r ∈ uIcc a b, φ (u r) = ψ (u r)) :
    EVIInequality φ lam u w a b ↔ EVIInequality ψ lam u w a b := by
  have hint : (∫ r in a..b, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2)) =
      ∫ r in a..b, ((ψ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) :=
    intervalIntegral.integral_congr fun r hr ↦ by simp only [hu r hr]
  simp only [EVIInequality, hw, hint]

/-- Transfer a solution when the energies agree along the positive-time curve and at its
observers. -/
theorem isEVISolutionOn_congr_energy {φ ψ : X → EReal} {lam : ℝ} {W : Set X} {u : ℝ → X}
    (h : IsEVISolutionOn φ lam W u) (hu : ∀ t : ℝ, 0 < t → φ (u t) = ψ (u t))
    (hW : ∀ w ∈ W, φ w = ψ w) : IsEVISolutionOn ψ lam W u := by
  refine ⟨?_, h.continuousOn, ?_, ?_, ?_⟩
  · intro t ht
    change ψ (u t) < ⊤
    rw [← hu t ht]
    exact h.mem_dom t ht
  · intro a b ha hab
    refine (h.intervalIntegrable a b ha hab).congr fun r hr ↦ ?_
    rw [uIoc_of_le hab] at hr
    exact congrArg EReal.toReal (hu r (ha.trans hr.1))
  · intro w hw a b ha hab
    apply (eviInequality_congr_energy (hW w hw) ?_).mp (h.evi w hw a b ha hab)
    intro r hr
    rw [uIcc_of_le hab.le] at hr
    exact hu r (ha.trans_le hr.1)
  · intro w hw
    change ψ w < ⊤
    rw [← hW w hw]
    exact h.observer_mem_dom hw

/-- Solving the restricted energy is equivalent to observing the original energy on the
restricted domain and keeping the positive-time trajectory in the set. -/
theorem isEVISolution_restrictTo_iff (φ : X → EReal) (A : Set X) (lam : ℝ) (u : ℝ → X) :
    IsEVISolution (restrictTo φ A) lam u ↔
      IsEVISolutionOn φ lam (A ∩ dom φ) u ∧ ∀ t : ℝ, 0 < t → u t ∈ A := by
  change IsEVISolutionOn _ _ (dom _) _ ↔ _
  rw [dom_restrictTo]
  constructor
  · intro h
    have hA : ∀ t : ℝ, 0 < t → u t ∈ A := fun t ht ↦ by
      have hm := h.mem_dom t ht
      rw [dom_restrictTo] at hm
      exact hm.1
    exact ⟨isEVISolutionOn_congr_energy h (fun t ht ↦ restrictTo_of_mem (hA t ht))
      (fun _ hw ↦ restrictTo_of_mem hw.1), hA⟩
  · rintro ⟨h, hA⟩
    exact isEVISolutionOn_congr_energy h (fun t ht ↦ (restrictTo_of_mem (hA t ht)).symm)
      (fun _ hw ↦ (restrictTo_of_mem hw.1).symm)

/-- Through an isometry all intrinsic EVI observers correspond exactly to those of the
ambient energy extended by infinity off the image. -/
theorem isEVISolution_isometry_restrictTo_iff {i : X → Y} (hi : Isometry i)
    (φ : Y → EReal) (lam : ℝ) (u : ℝ → X) :
    IsEVISolution (φ ∘ i) lam u ↔ IsEVISolution (restrictTo φ (range i)) lam (i ∘ u) := by
  rw [isEVISolution_isometry_iff hi, isEVISolution_restrictTo_iff]
  exact ⟨fun h ↦ ⟨h, fun t _ ↦ mem_range_self (u t)⟩, And.left⟩

end Solutions

/-- Push an intrinsic evolution into the ambient space, using the identity off the image. -/
noncomputable def extendFlow {X Y : Type*} (i : X → Y) (S : ℝ → X → X) (t : ℝ) : Y → Y :=
  Function.extend i (i ∘ S t) id

/-- The extended evolution agrees with the given evolution at every image point and time. -/
theorem extendFlow_apply_image {X Y : Type*} {i : X → Y} (hi : Function.Injective i)
    (S : ℝ → X → X) (t : ℝ) (x : X) : extendFlow i S t (i x) = i (S t x) :=
  hi.extend_apply _ _ x

/-- Any preimage on the range can be used to evaluate the extension. -/
theorem extendFlow_apply_of_preimage {X Y : Type*} {i : X → Y} (hi : Function.Injective i)
    (S : ℝ → X → X) (t : ℝ) {x : X} {y : Y} (hxy : i x = y) :
    extendFlow i S t y = i (S t x) := hxy ▸ extendFlow_apply_image hi S t x

/-- Transport a semigroup of EVI solutions, preserving the image of its original domain. -/
theorem isEVIFlow_extendFlow {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {i : X → Y} (hi : Isometry i) {φ : Y → EReal} {lam : ℝ} {D : Set X} {S : ℝ → X → X}
    (h : IsEVIFlow (φ ∘ i) lam D S) :
    IsEVIFlow (restrictTo φ (range i)) lam (i '' D) (extendFlow i S) := by
  have he := extendFlow_apply_image hi.injective S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t ht _ ⟨x, hx, rfl⟩
    rw [he]
    exact mem_image_of_mem i (h.mapsTo t ht hx)
  · rintro _ ⟨x, hx, rfl⟩
    rw [he, h.map_zero x hx]
  · rintro s t hs ht _ ⟨x, hx, rfl⟩
    rw [he, he, he, h.semigroup s t hs ht x hx]
  · intro t ht
    apply hi.isEmbedding.isInducing.continuousOn_image_iff.mpr
    have heq : extendFlow i S t ∘ i = i ∘ S t := funext (he t)
    rw [heq]
    exact hi.continuous.comp_continuousOn (h.continuousOn t ht)
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [he, Function.comp_def] using
      (isEVISolution_isometry_restrictTo_iff hi φ lam (fun t ↦ S t x)).mp (h.solution x hx)
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [StartsAt, he, Function.comp_def] using
      hi.continuous.continuousAt.tendsto.comp (h.startsAt x hx)

/-- Two flows of the same energy agree on their common domain at every nonnegative time. -/
theorem eviFlows_eqOn {Y : Type*} [MetricSpace Y] {φ : Y → EReal} {lam : ℝ} {D : Set Y}
    {S T : ℝ → Y → Y} (hS : IsEVIFlow φ lam D S) (hT : IsEVIFlow φ lam D T)
    {t : ℝ} (ht : 0 ≤ t) : EqOn (S t) (T t) D := by
  intro y hy
  rcases ht.eq_or_lt with h | h
  · rw [← h, hS.map_zero y hy, hT.map_zero y hy]
  · exact evi_unique (hS.solution y hy) (hT.solution y hy) (hS.startsAt y hy) (hT.startsAt y hy) h

end EVIPaper.Sec6
