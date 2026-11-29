/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Cost preservation, empty subsets and closed images under extension by zero. -/

open EVIPaper MeasureTheory PhysicalCone Set Filter
open scoped Topology ENNReal

-- The derived metric on the open interval is incomplete. Both raw distance formulas still agree.
example (μ ν : HKMeasure (Ioo (0 : ℝ) 1)) (p q : SHKMeasure (Ioo (0 : ℝ) 1)) :
    hkDistance μ.extend ν.extend = hkDistance μ ν ∧
    Real.arccos (1 - hkDistance p.extend.toHKMeasure q.extend.toHKMeasure ^ 2 / 2) =
      Real.arccos (1 - hkDistance p.toHKMeasure q.toHKMeasure ^ 2 / 2) :=
  ⟨hkDistance_extend measurableSet_Ioo μ ν, shkAngle_extend measurableSet_Ioo p q⟩

-- The complement of a full subdomain imposes no support condition on either carrier.
example {X : Type*} [MeasurableSpace X] :
    range (HKMeasure.extend (s := (univ : Set X))) = univ ∧
    range (SHKMeasure.extend (s := (univ : Set X))) = univ := by
  simp [HKMeasure.range_extend MeasurableSet.univ, SHKMeasure.range_extend MeasurableSet.univ]

-- No probability on the ambient space extends from the empty set.
example {X : Type*} [MeasurableSpace X] (ν : SHKMeasure X) :
    ν ∉ range (SHKMeasure.extend (s := (∅ : Set X))) := by
  rw [SHKMeasure.range_extend MeasurableSet.empty]
  simp

-- Even the empty subdomain retains arbitrary ordinary plan mass at the pair of apexes.
example (β : FiniteMeasure Unit) :
    let α := β.map (fun _ ↦ ((apex : PhysicalCone ℝ), apex))
    let j := ConePair.subtypeInclusion (s := (∅ : Set ℝ))
    (α.comap j).map j = α ∧ α.mass = β.mass := by
  refine ⟨?_, FiniteMeasureOps.mass_map β measurable_const⟩
  apply AdmissiblePlan.map_comap_subtypeInclusion MeasurableSet.empty
    (μ := (⟨0⟩ : HKMeasure (∅ : Set ℝ))) (ν := ⟨0⟩)
  constructor <;> simp [homogeneousMarginalAt_const_apex, HKMeasure.extend]

-- A measure outside a closed half-line cannot belong to the image.
example : (⟨FiniteMeasureOps.pointMass (-1 : ℝ)⟩ : HKMeasure ℝ) ∉
    range (HKMeasure.extend (s := Ici (0 : ℝ))) := by
  rw [HKMeasure.range_extend measurableSet_Ici]
  change ¬ Measure.dirac (-1 : ℝ) (Ici 0)ᶜ = 0
  simp [indicator]

section
variable {X : Type*} [MeasurableSpace X] {s : Set X}

-- Both ordinary feasibility constraints can be recovered from their ambient images.
example (hs : MeasurableSet s) (μ ν : HKMeasure s)
    (β : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (hβ : AdmissiblePlan μ.extend ν.extend β) :
    AdmissiblePlan μ ν (β.comap (ConePair.subtypeInclusion (s := s))) := by
  apply (admissiblePlan_extend_iff hs μ ν _).mp
  rwa [hβ.map_comap_subtypeInclusion hs]

-- The equality for each plan uses only a base distance function with its restriction on s.
example [Dist X] (hs : MeasurableSet s) (α : FiniteMeasure (PhysicalCone s × PhysicalCone s)) :
    letI : Dist s := ⟨fun x y ↦ dist (x : X) (y : X)⟩
    conePlanCost (α.map ConePair.subtypeInclusion) = conePlanCost α :=
  conePlanCost_map_subtypeInclusion hs α

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [hs : IsClosed s]

-- Both metrics on a closed subdomain give their ambient distances.
example (μ₀ μ₁ : HKMeasure s) (ν₀ ν₁ : SHKMeasure s) :
    dist μ₀.extend μ₁.extend = dist μ₀ μ₁ ∧ dist ν₀.extend ν₁.extend = dist ν₀ ν₁ :=
  Sec2.prelim_normalise_subdomain_dist μ₀ μ₁ ν₀ ν₁

-- An ambient HK limit of extensions comes from a finite measure on the same closed set.
example {ι : Type*} {l : Filter ι} [l.NeBot] (μs : ι → HKMeasure s) (μ : HKMeasure X)
    (h : Tendsto (fun i ↦ (μs i).extend) l (𝓝 μ)) : ∃ η : HKMeasure s, η.extend = μ :=
  HKMeasure.isClosedEmbedding_extend.isClosed_range.mem_of_tendsto h
    (Eventually.of_forall fun i ↦ mem_range_self (μs i))

-- The corresponding confinement also holds for angular SHK limits of probabilities.
example {ι : Type*} {l : Filter ι} [l.NeBot] (νs : ι → SHKMeasure s) (ν : SHKMeasure X)
    (h : Tendsto (fun i ↦ (νs i).extend) l (𝓝 ν)) : ∃ η : SHKMeasure s, η.extend = ν :=
  SHKMeasure.isClosedEmbedding_extend.isClosed_range.mem_of_tendsto h
    (Eventually.of_forall fun i ↦ mem_range_self (νs i))

end
