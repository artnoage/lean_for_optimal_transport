module

public import CurvatureSign.Complexes.WassersteinObserver

/-!
# Transfer of a common potential to quadratic Wasserstein space

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped NNReal

private theorem average_comparison {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {outCost inCost ba bb bx pairing turn h2 k2 : Ω → ℝ} (C : ℝ)
    (ho : Integrable outCost m) (hi : Integrable inCost m) (ha : Integrable ba m)
    (hb : Integrable bb m) (hx : Integrable bx m) (hP : Integrable pairing m)
    (ht : Integrable turn m) (hh : Integrable h2 m) (hk : Integrable k2 m)
    (H : ∀ᵐ ω ∂m, outCost ω - inCost ω - (ba ω + bb ω - 2*bx ω) ≤
      pairing ω + C*(turn ω + h2 ω + k2 ω)) :
    (∫ ω, outCost ω ∂m) - (∫ ω, inCost ω ∂m) -
      ((∫ ω, ba ω ∂m) + (∫ ω, bb ω ∂m) - 2*(∫ ω, bx ω ∂m)) ≤
      (∫ ω, pairing ω ∂m) + C*((∫ ω, turn ω ∂m) + (∫ ω, h2 ω ∂m) + ∫ ω, k2 ω ∂m) := by
  let mean (f : Ω → ℝ) := ∫ ω, f ω ∂m
  have add {f g : Ω → ℝ} (hf : Integrable f m) (hg : Integrable g m) :
      mean (f+g) = mean f+mean g := integral_add hf hg
  have sub {f g : Ω → ℝ} (hf : Integrable f m) (hg : Integrable g m) :
      mean (f-g) = mean f-mean g := integral_sub hf hg
  have scale (c : ℝ) (f : Ω → ℝ) : mean (c • f) = c*mean f := integral_const_mul c f
  have coeffX : Integrable ((2:ℝ) • bx) m := hx.const_mul 2
  have coeffT : Integrable (C • (turn+h2+k2)) m := ((ht.add hh).add hk).const_mul C
  have L := (ho.sub hi).sub ((ha.add hb).sub coeffX)
  have R := hP.add coeffT
  have bound : mean (outCost-inCost-(ba+bb-(2:ℝ) • bx)) ≤
      mean (pairing+C • (turn+h2+k2)) := integral_mono_ae L R H
  rw [sub (ho.sub hi) ((ha.add hb).sub coeffX),sub ho hi,sub (ha.add hb) coeffX,
    add ha hb,scale,add hP coeffT,scale,add (ht.add hh) hk,add ht hh] at bound
  exact bound

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact geodesic base, a continuous common potential transfers to
quadratic Wasserstein space by integration, with the same comparison constant.
The comparison holds for every prescribed triple of Wasserstein arms. -/
theorem CommonPotentialBound.wasserstein (g : GeodesicSpace X) {B : X → ℝ} {C : ℝ}
    (H : CommonPotentialBound B C) (hB : Continuous B) (hC : 0 ≤ C) :
    CommonPotentialBound (wassersteinPotential B) C := by
  let : MeasurableSpace (particleGeodesics X) := borel _
  let : BorelSpace (particleGeodesics X) := ⟨rfl⟩
  intro a x b w ξ ζ η hξ hζ hη
  have eqζ := hξ.2.1.trans hζ.2.1.symm
  have eqη := hξ.2.1.trans hη.2.1.symm
  obtain ⟨α,β,θ,ν,hα,hβ,hθ,lp,lq,lr,origin⟩ :=
    exists_three_prescribed_particle_lifts g hξ.1 hζ.1 hη.1 eqζ eqη
  let Ω := (particleGeodesics X × particleGeodesics X) × particleGeodesics X
  let p (z : Ω) := z.1.1
  let q (z : Ω) := z.1.2
  let r (z : Ω) := z.2
  have hp : Measurable p := measurable_fst.comp measurable_fst
  have hq : Measurable q := measurable_snd.comp measurable_fst
  have hr : Measurable r := measurable_snd
  have oζ : ∀ᵐ z ∂ν.toMeasure, particlePath (p z) 0 = particlePath (q z) 0 := by
    simpa only [← particlePath_at,show ((0:unitInterval):ℝ) = 0 by rfl] using origin.mono (fun _ h ↦ h.1)
  have oη : ∀ᵐ z ∂ν.toMeasure, particlePath (p z) 0 = particlePath (r z) 0 := by
    simpa only [← particlePath_at,show ((0:unitInterval):ℝ) = 0 by rfl] using origin.mono (fun _ h ↦ h.2)
  let s (f : Ω → particleGeodesics X) (t : ℝ) (z : Ω) := particlePath (f z) t
  let speed (f : Ω → particleGeodesics X) (z : Ω) := dist (s f 0 z) (s f 1 z)^2
  have meas {f : Ω → particleGeodesics X} (hf : Measurable f) (t : ℝ) : Measurable (s f t) :=
    (continuous_particlePath t).measurable.comp hf
  have cost {f j : Ω → X} (hf : Measurable f) (hj : Measurable j) :
      Integrable (fun z ↦ Fsq (j z) (f z)) ν.toMeasure :=
    (integrable_particle_sq_dist ν hf hj).const_mul (1/2)
  have energy {f : Ω → particleGeodesics X} (hf : Measurable f) : Integrable (speed f) ν.toMeasure :=
    integrable_particle_sq_dist ν (meas hf 0) (meas hf 1)
  have pointwise : ∀ᵐ z ∂ν.toMeasure,
      Fsq (s r 1 z) (s q 1 z) - Fsq (s r 1 z) (s r 0 z) -
        (B (s p 1 z) + B (s q 1 z) - 2*B (s p 0 z)) ≤
      upProd (particlePath (p z)) (particlePath (r z)) +
        C*(sqrt (DeltaSq (particlePath (p z)) (particlePath (q z))) + speed p z + speed q z) := by
    filter_upwards [oζ,oη] with z eq1 eq2
    have H' := H (ξ := particlePath (p z)) (ζ := particlePath (q z)) (η := particlePath (r z))
      ⟨particlePath_geodesic _,rfl,rfl⟩ ⟨particlePath_geodesic _,eq1.symm,rfl⟩
      ⟨particlePath_geodesic _,eq2.symm,rfl⟩
    simpa only [speed,s,← eq1,← eq2] using H'
  have integrated := average_comparison C (cost (meas hq 1) (meas hr 1)) (cost (meas hr 0) (meas hr 1))
    (integrable_particle_potential ν hp hB 1) (integrable_particle_potential ν hq hB 1)
    (integrable_particle_potential ν hp hB 0) (integrable_particle_upProd ν hp hr oη)
    (integrable_particle_turn ν hp hq oζ).2 (energy hp) (energy hq) pointwise
  have obs := particle_observer_costs hβ hθ ν hq hr lq lr
  have pairBound := integral_particle_upProd_le hα hθ hξ.1 hη.1 eqη ν hp hr lp lr oη
  have turnBound := (integral_particle_turn_le hα hβ hξ.1 hζ.1 eqζ ν hp hq lp lq oζ).2
  have Ba := hα.potential_mean ν hp lp hB 1
  have Bb := hβ.potential_mean ν hq lq hB 1
  have Bx := hα.potential_mean ν hp lp hB 0
  have sqp := (hα.marginals_and_speed ν hp lp).2
  have sqq := (hβ.marginals_and_speed ν hq lq).2
  simp only [← particlePath_at,show ((0:unitInterval):ℝ) = 0 by rfl,show ((1:unitInterval):ℝ) = 1 by rfl] at sqp sqq
  simp only [show ((0:unitInterval):ℝ) = 0 by rfl,show ((1:unitInterval):ℝ) = 1 by rfl] at Ba Bb Bx
  dsimp only [s,speed] at integrated
  rw [← Ba,← Bb,← Bx,← sqp,← sqq,← obs.2] at integrated
  rw [hξ.2.1,hξ.2.2,hζ.2.1,hζ.2.2,hη.2.1,hη.2.2] at integrated
  have outgoing := obs.1
  rw [hη.2.2,hζ.2.2] at outgoing
  linarith only [integrated,outgoing,pairBound,mul_le_mul_of_nonneg_left turnBound hC]

/-- A Lipschitz common potential on a nonempty compact geodesic metric base
yields EVI generation and existence of exact schemes on its Wasserstein space. -/
theorem CommonPotentialBound.wasserstein_generation (o : X) (g : GeodesicSpace X)
    {B : X → ℝ} {C : ℝ} {L : ℝ≥0} (H : CommonPotentialBound B C) (hC : 0 ≤ C)
    (hB : LipschitzWith L B) {φ : Wasserstein X 2 → EReal} {lam : ℝ} (hbot : NeverBot φ)
    (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam) :
    (∃ S, MovementConclusions φ lam S) ∧
    ∀ x ∈ dom φ, ∀ h : ℝ, 0 < h → ∃ U : ℕ → Wasserstein X 2, U 0 = x ∧ IsMMScheme φ h U := by
  let : CompactSpace (Wasserstein X 2) := compact_wasserstein_two o
  exact CommonPotentialBound.compact_generation (compact_wasserstein_geodesic g)
    (H.wasserstein g hB.continuous hC) hC (wassersteinPotential_lipschitz hB) hbot hdom hlsc hφ

end CurvatureSign
