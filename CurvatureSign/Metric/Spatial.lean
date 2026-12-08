module

public import CurvatureSign.Metric.Split
public import Mathlib.Analysis.Convex.Deriv

/-!
# A spatial split across one node

The incoming function is `A` and the outgoing function is `G`. The hypotheses on a moving
chord hold on the entire parameter interval. The angle estimate uses the right derivative
with respect to that interval's time parameter, including the speed of the chord.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [PseudoMetricSpace X]

/-- The derivative of the spatial function along the arm, in its given parameter. -/
noncomputable def chordRightDeriv (A : X → ℝ) (γ : ℝ → X) : ℝ :=
  derivWithin (fun t ↦ A (γ t)) (Ioi 0) 0

/-- The coefficient of the quadratic correction for a unit-time chord. -/
noncomputable def chordQuadratic (K : ℝ) (γ : ℝ → X) : ℝ := K / 2 * dist (γ 0) (γ 1) ^ 2

/-- The spatial decomposition, Lipschitz bounds and two one-sided curvature bounds on one arm. -/
structure SpatialChord (w : X) (A G : X → ℝ) (L KA KG : ℝ) (γ : ℝ → X) : Prop where
  split : ∀ t ∈ Icc (0 : ℝ) 1, Fsq w (γ t) = A (γ t) + G (γ t)
  lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    |A (γ s) - A (γ t)| ≤ L * dist (γ s) (γ t) ∧
    |G (γ s) - G (γ t)| ≤ L * dist (γ s) (γ t)
  incoming : ConvexOn ℝ (Icc 0 1) (fun t ↦ A (γ t) + chordQuadratic KA γ * t ^ 2)
  outgoing : ConcaveOn ℝ (Icc 0 1) (fun t ↦ G (γ t) - chordQuadratic KG γ * t ^ 2)

/-- At the left endpoint a lower bound on convex secants gives a finite right derivative.
The quadratic correction has zero derivative there. -/
private theorem semiconvex_endpoint (f : ℝ → ℝ) {q B : ℝ} (hq : 0 ≤ q)
    (hc : ConvexOn ℝ (Icc 0 1) (fun t ↦ f t + q * t ^ 2))
    (hlower : ∀ t ∈ Ioo (0 : ℝ) 1, -B * t ≤ f t - f 0) :
    HasDerivWithinAt f (derivWithin f (Ioi 0) 0) (Ioi 0) 0 ∧
      derivWithin f (Ioi 0) 0 ≤ f 1 - f 0 + q := by
  let g := fun t : ℝ ↦ f t + q * t ^ 2
  have hm : MonotoneOn (slope g 0) (Ioo 0 1) :=
    (hc.monotoneOn_slope_gt zero_mem_unit).mono fun _ ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1⟩
  have hb : BddBelow (slope g 0 '' Ioo 0 1) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
    dsimp [g]
    nlinarith [hlower t ht, mul_nonneg hq (sq_nonneg t)]
  let d := sInf (slope g 0 '' Ioo 0 1)
  have hd : HasDerivWithinAt g d (Ioi 0) 0 :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
      (hm.tendsto_nhdsWithin_Ioo_right (by simp) hb)
  have hq' : HasDerivAt (fun t : ℝ ↦ q * t ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul q)
  have hf : HasDerivWithinAt f d (Ioi 0) 0 := by
    convert hd.sub hq'.hasDerivWithinAt using 1
    · ext t
      simp [g]
    · simp
  rw [hf.derivWithin (uniqueDiffWithinAt_Ioi 0)]
  refine ⟨hf, ?_⟩
  have hs := hc.le_slope_of_hasDerivWithinAt_Ioi zero_mem_unit one_mem_unit zero_lt_one hd
  simpa [slope_def_field, add_sub_right_comm] using hs

private theorem SpatialChord.incoming_deriv {w : X} {A G : X → ℝ} {L KA KG : ℝ} {γ : ℝ → X}
    (h : SpatialChord w A G L KA KG γ) (hγ : IsGeodesic γ) (hKA : 0 ≤ KA) :
    HasDerivWithinAt (fun t ↦ A (γ t)) (chordRightDeriv A γ) (Ioi 0) 0 ∧
      chordRightDeriv A γ ≤ A (γ 1) - A (γ 0) + chordQuadratic KA γ := by
  apply semiconvex_endpoint (fun t ↦ A (γ t)) (B := L * dist (γ 0) (γ 1))
  · exact mul_nonneg (div_nonneg hKA (by norm_num)) (sq_nonneg _)
  · exact h.incoming
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hb := (le_abs_self _).trans (h.lip 0 zero_mem_unit t ht').1
    rw [hγ.dist_zero_left ht'] at hb
    linarith only [hb]

/-- The right derivative used in the angle test exists, including at a stationary arm. -/
theorem SpatialChord.hasDerivWithinAt_incoming {w : X} {A G : X → ℝ} {L KA KG : ℝ} {γ : ℝ → X}
    (h : SpatialChord w A G L KA KG γ) (hγ : IsGeodesic γ) (hKA : 0 ≤ KA) :
    HasDerivWithinAt (fun t ↦ A (γ t)) (chordRightDeriv A γ) (Ioi 0) 0 :=
  (h.incoming_deriv hγ hKA).1

/-- The initial derivative of the incoming function is bounded by the Lipschitz constant
times the speed, including on a stationary chord. -/
theorem SpatialChord.abs_incoming_deriv_le {w : X} {A G : X → ℝ} {L KA KG : ℝ} {γ : ℝ → X}
    (h : SpatialChord w A G L KA KG γ) (hγ : IsGeodesic γ) (hKA : 0 ≤ KA) :
    |chordRightDeriv A γ| ≤ L * dist (γ 0) (γ 1) := by
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (h.incoming_deriv hγ hKA).1
  apply le_of_tendsto htend.abs
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  rw [slope_def_field, sub_zero, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
  have bound := (h.lip t ht' 0 zero_mem_unit).1
  rw [dist_comm (γ t), hγ.dist_zero_left ht'] at bound
  linarith only [bound]

/-- The outgoing secant plus the incoming derivative on the same arm is bounded by the
negative observer pairing and the outgoing quadratic error. -/
private theorem SpatialChord.outgoing_secant {w : X} {A G : X → ℝ} {L KA KG : ℝ}
    {γ η : ℝ → X} (h : SpatialChord w A G L KA KG γ) (hγ : IsGeodesic γ)
    (hη : IsGeodesicBetween η (γ 0) w) (hKA : 0 ≤ KA) (hKG : 0 ≤ KG) :
    G (γ 1) - G (γ 0) - chordQuadratic KG γ + chordRightDeriv A γ ≤ -upProd γ η := by
  let q := chordQuadratic KG γ
  have hq : 0 ≤ q := mul_nonneg (div_nonneg hKG (by norm_num)) (sq_nonneg _)
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (h.incoming_deriv hγ hKA).1
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (tendsto_const_nhds.add htend)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, cp_firstvar_eventually hγ hη hε] with t ht hfv
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hs := h.outgoing.antitoneOn_slope_gt zero_mem_unit
    (show t ∈ {y ∈ Icc (0 : ℝ) 1 | 0 < y} from ⟨ht', ht.1⟩)
    (show (1 : ℝ) ∈ {y ∈ Icc (0 : ℝ) 1 | 0 < y} from ⟨one_mem_unit, zero_lt_one⟩) ht.2
  simp only [slope_def_field, sub_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
    mul_zero, mul_one, div_one] at hs ⊢
  rw [le_div_iff₀ ht.1] at hs
  have hsplit := h.split t ht'
  have hzero := h.split 0 zero_mem_unit
  unfold Fsq at hsplit hzero
  rw [div_le_iff₀ (by linarith only [ht.1] : 0 < 2 * t)] at hfv
  apply le_sub_iff_add_le'.mp
  rw [div_le_iff₀ ht.1]
  dsimp [q] at hq
  nlinarith only [hs, hfv, hsplit, hzero, mul_nonneg hq (sq_nonneg t)]

/-- The mixed node inequality on the three supplied chords. The bound uses the chosen
backward arm and holds also for stationary arms and an observer at the node. -/
theorem spatial_node_le {a x b w : X} {A G : X → ℝ} {L KA KG err : ℝ} {ξ ζ η : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (hη : IsGeodesicBetween η x w) (hA : 0 ≤ KA) (hG : 0 ≤ KG)
    (hin : SpatialChord w A G L KA KG ξ) (hout : SpatialChord w A G L KA KG ζ)
    (hangle : -err ≤ upProd ξ η + upProd ζ η + chordRightDeriv A ξ + chordRightDeriv A ζ) :
    A x - A a + (G b - G x) ≤ upProd ξ η + err + KA / 2 * dist x a ^ 2 +
      KG / 2 * dist x b ^ 2 := by
  have hi := (hin.incoming_deriv hξ.1 hA).2
  have ho := hout.outgoing_secant hζ.1 (hζ.2.1.symm ▸ hη) hA hG
  simp only [chordQuadratic, hξ.2.1, hξ.2.2, hζ.2.1, hζ.2.2] at hi ho
  linarith

end CurvatureSign
