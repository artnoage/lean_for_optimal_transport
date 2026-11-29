module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec6.IsometricFlow
public import EVIPaper.Sec8.Sublevel

/-! codex. Transport of sublevel trajectories through an isometry, following antigravity §136. -/

@[expose] public section

namespace EVIPaper.Sec8

open Set EVIPaper.Sec2 EVIPaper.Sec6

/-- The finite real sublevels of the restricted energy are exactly the images of the
corresponding intrinsic sublevels. -/
theorem sublevel_restrictTo_range {X Y : Type*} (i : X → Y) (φ : Y → EReal) (c : ℝ) :
    sublevel (restrictTo φ (range i)) c = i '' sublevel (φ ∘ i) c := by
  ext y
  constructor
  · intro hy
    have hym := sublevel_subset_dom _ _ hy
    rw [dom_restrictTo] at hym
    obtain ⟨x, rfl⟩ := hym.1
    refine ⟨x, ?_, rfl⟩
    change restrictTo φ (range i) (i x) ≤ (c : EReal) at hy
    rwa [restrictTo_of_mem (mem_range_self x)] at hy
  · rintro ⟨x, hx, rfl⟩
    change restrictTo φ (range i) (i x) ≤ (c : EReal)
    rwa [restrictTo_of_mem (mem_range_self x)]

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {i : X → Y}

private theorem image_evi_iff (hi : Isometry i) (φ : Y → EReal) (κ : ℝ) (u : ℝ → X)
    (v : X) (s t : ℝ) :
    EVIInequality (φ ∘ i) κ u v s t ↔
      EVIInequality (restrictTo φ (range i)) κ (i ∘ u) (i v) s t := by
  have he : restrictTo φ (range i) ∘ i = φ ∘ i :=
    funext fun x ↦ restrictTo_of_mem (mem_range_self x)
  simpa only [he] using eviInequality_isometry_iff hi (restrictTo φ (range i)) κ u v s t

/-- Base EVI solutions transfer in both directions on every finite energy level. -/
theorem isBaseSolution_isometry_restrictTo_iff (hi : Isometry i) (φ : Y → EReal)
    (c κ : ℝ) (u : ℝ → X) :
    IsBaseSolution (φ ∘ i) c κ u ↔ IsBaseSolution (restrictTo φ (range i)) c κ (i ∘ u) := by
  have hm (x : X) : i x ∈ sublevel (restrictTo φ (range i)) c ↔ x ∈ sublevel (φ ∘ i) c := by
    change restrictTo φ (range i) (i x) ≤ _ ↔ φ (i x) ≤ _
    rw [restrictTo_of_mem (mem_range_self x)]
  constructor
  · intro h
    refine ⟨hi.comp_continuousOn_iff.mpr h.continuousOn, fun t ht ↦ (hm _).mpr (h.mem t ht), ?_⟩
    intro w hw
    rw [sublevel_restrictTo_range] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact fun s t hs hst ↦ (image_evi_iff hi φ κ u v s t).mp (h.evi v hv s t hs hst)
  · intro h
    refine ⟨hi.comp_continuousOn_iff.mp h.continuousOn, fun t ht ↦ (hm _).mp (h.mem t ht), ?_⟩
    exact fun v hv s t hs hst ↦
      (image_evi_iff hi φ κ u v s t).mpr (h.evi (i v) ((hm v).mpr hv) s t hs hst)

/-- The sublevel EVI, including the time-zero energy and the varying observer level, is
preserved by every isometry. -/
theorem isSublevelSolution_isometry_restrictTo_iff (hi : Isometry i) (φ : Y → EReal)
    (lamc : ℝ → ℝ) (u : ℝ → X) : IsSublevelSolution (φ ∘ i) lamc u ↔
      IsSublevelSolution (restrictTo φ (range i)) lamc (i ∘ u) := by
  have he (t : ℝ) : restrictTo φ (range i) ((i ∘ u) t) = (φ ∘ i) (u t) :=
    restrictTo_of_mem (mem_range_self (u t))
  have hdom : (i ∘ u) 0 ∈ dom (restrictTo φ (range i)) ↔ u 0 ∈ dom (φ ∘ i) := by
    change restrictTo φ (range i) ((i ∘ u) 0) < ⊤ ↔ _
    rw [he]
    rfl
  constructor
  · intro h
    refine ⟨hi.comp_continuousOn_iff.mpr h.continuousOn, hdom.mpr h.init_mem_dom, ?_, ?_⟩
    · intro t ht
      simpa only [he] using h.energy_le t ht
    · intro c hc w hw
      rw [he] at hc
      rw [sublevel_restrictTo_range] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact fun s t hs hst ↦ (image_evi_iff hi φ (lamc c) u v s t).mp (h.evi c hc v hv s t hs hst)
  · intro h
    refine ⟨hi.comp_continuousOn_iff.mp h.continuousOn, hdom.mp h.init_mem_dom, ?_, ?_⟩
    · intro t ht
      simpa only [he] using h.energy_le t ht
    · intro c hc v hv s t hs hst
      have hv' : i v ∈ sublevel (restrictTo φ (range i)) c := by
        rw [sublevel_restrictTo_range]
        exact mem_image_of_mem i hv
      exact (image_evi_iff hi φ (lamc c) u v s t).mpr
        (h.evi c ((he 0).trans_le hc) (i v) hv' s t hs hst)

/-- The extended sublevel family satisfies the flow field required in Section 8 on the image. -/
theorem sublevelFlow_extendFlow (hi : Isometry i) {φ : Y → EReal} {lamc : ℝ → ℝ}
    {S : ℝ → X → X} (h : ∀ x ∈ dom (φ ∘ i),
      S 0 x = x ∧ IsSublevelSolution (φ ∘ i) lamc (fun t ↦ S t x)) :
    ∀ y ∈ range i ∩ dom φ, extendFlow i S 0 y = y ∧
      IsSublevelSolution (restrictTo φ (range i)) lamc (fun t ↦ extendFlow i S t y) := by
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  obtain ⟨h₀, hS⟩ := h x hx
  refine ⟨(extendFlow_apply_image hi.injective S 0 x).trans (congrArg i h₀), ?_⟩
  simpa only [extendFlow_apply_image hi.injective, Function.comp_def] using
    (isSublevelSolution_isometry_restrictTo_iff hi φ lamc (fun t ↦ S t x)).mp hS

end EVIPaper.Sec8
