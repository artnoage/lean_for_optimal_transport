module

/- Written by codex. -/

public import GradientFlows.Ch1.Reparametrization

/-!
# Vector and metric derivatives of absolutely continuous curves

Ambrosio–Gigli–Savaré, second edition (2008), Remark 1.1.3, p. 25.
Finite-dimensional real targets admit a vector derivative almost everywhere. In a real
Banach space the integral formula also holds whenever a.e. differentiability is given.
-/

@[expose] public section

namespace GradientFlows

open Set Filter MeasureTheory Function
open scoped ENNReal Topology Interval

variable {p : ℝ≥0∞} {I : Set ℝ}

/-- The metric definition of `AC^p` gives absolute continuity in Mathlib's disjoint-interval
sense on every compact subinterval. -/
theorem IsACp.absolutelyContinuousOnInterval {X : Type*} [PseudoMetricSpace X] {v : ℝ → X}
    (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : AbsolutelyContinuousOnInterval v a b := by
  let m := fun t ↦ (metricDeriv v t).toReal
  let G := fun x ↦ ∫ r in a..x, m r
  have hAC : AbsolutelyContinuousOnInterval G a b :=
    (hv.intervalIntegrable_metricDeriv hI hp ha hb).absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc
  have hle {x y : ℝ} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      dist (v x) (v y) ≤ dist (G x) (G y) := by
    have hxI := hI.uIcc_subset ha hb hx
    have hyI := hI.uIcc_subset ha hb hy
    rw [Real.dist_eq]
    simp only [G, m, intervalIntegral.integral_interval_sub_left
      (hv.intervalIntegrable_metricDeriv hI hp ha hxI) (hv.intervalIntegrable_metricDeriv hI hp ha hyI)]
    rw [dist_comm]
    exact dist_le_abs_integral (I := I) (v := v) (g := m)
      (fun {_} hs {_} ht hst ↦ hv.dist_le_integral_metricDeriv hI hp hs ht hst) hyI hxI
  rw [absolutelyContinuousOnInterval_iff] at hAC ⊢
  intro ε hε
  obtain ⟨δ, hδ, hlen⟩ := hAC ε hε
  exact ⟨δ, hδ, fun E hE hδ' ↦ lt_of_le_of_lt (Finset.sum_le_sum
    (fun i hi ↦ hle (hE.1 i hi).1 (hE.1 i hi).2)) (hlen E hE hδ')⟩

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {v : ℝ → B}

/-- At any point admitting a vector derivative the metric speed is its norm, (1.1.6). -/
theorem metricDeriv_eq_of_hasDerivAt {t : ℝ} {w : B} (hd : HasDerivAt v w t) :
    metricDeriv v t = ENNReal.ofReal ‖w‖ := by
  have h := ENNReal.tendsto_ofReal hd.tendsto_slope.norm
  apply Tendsto.limsup_eq (h.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [edist_div_ofReal_abs hs, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs,
    dist_eq_norm, div_eq_inv_mul]

/-- A finite-dimensional `AC^p` curve has an ordinary vector derivative almost everywhere. -/
theorem IsACp.ae_differentiableAt [FiniteDimensional ℝ B] (hI : I.OrdConnected) (hp : 1 ≤ p)
    (hv : IsACp p v I) : ∀ᵐ t ∂volume.restrict I, DifferentiableAt ℝ v t := by
  have hBV : LocallyBoundedVariationOn v I := by
    intro a b ha hb
    rw [inter_eq_right.mpr (hI.out ha hb)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hv.eVariationOn_le hI hp ha hb)
  apply (ae_restrict_iff' hI.measurableSet).2
  filter_upwards [hBV.ae_differentiableWithinAt_of_mem, hI.ae_mem_interior] with t ht hti htI
  exact (ht htI).differentiableAt (mem_interior_iff_mem_nhds.mp (hti htI))

/-- The derivative of an a.e. differentiable `AC^p` curve belongs to `Lp`. -/
theorem IsACp.memLp_deriv_of_ae_differentiable [CompleteSpace B] (hI : I.OrdConnected) (hp : 1 ≤ p)
    (hv : IsACp p v I) (hd : ∀ᵐ t ∂volume.restrict I, DifferentiableAt ℝ v t) :
    MemLp (deriv v) p (volume.restrict I) := by
  apply (hv.memLp_metricDeriv hI hp).mono' (aestronglyMeasurable_deriv _ _)
  filter_upwards [hd] with t ht
  simp [metricDeriv_eq_of_hasDerivAt ht.hasDerivAt]

/-- The vector-valued fundamental theorem (1.1.5) under the explicit hypothesis of a.e.
differentiability. Scalar testing avoids a Radon–Nikodým assumption in this implication. -/
theorem IsACp.sub_eq_integral_deriv_of_ae_differentiable [CompleteSpace B]
    (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I)
    (hd : ∀ᵐ t ∂volume.restrict I, DifferentiableAt ℝ v t) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    v b - v a = ∫ t in a..b, deriv v t := by
  have hm := hv.memLp_deriv_of_ae_differentiable hI hp hd
  have hloc := locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable hp)
  have hi : IntervalIntegrable (deriv v) volume a b :=
    (hloc.integrableOn_compact_subset (hI.uIcc_subset ha hb) isCompact_uIcc).intervalIntegrable
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
  intro L
  have hscalar := L.lipschitzWith.comp_absolutelyContinuousOnInterval
    (hv.absolutelyContinuousOnInterval hI hp ha hb)
  rw [map_sub, ← L.intervalIntegral_comp_comm hi]
  calc
    L (v b) - L (v a) = ∫ t in a..b, deriv (L ∘ v) t := hscalar.integral_deriv_eq_sub.symm
    _ = ∫ t in a..b, L (deriv v t) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(ae_restrict_iff' hI.measurableSet).1 hd] with t ht htu
      exact (L.hasFDerivAt.comp_hasDerivAt t
        (ht (hI.uIcc_subset ha hb (uIoc_subset_uIcc htu))).hasDerivAt).deriv

/-- **AGS Remark 1.1.3**, finite-dimensional case. The integral identity is required for every
pair of endpoints, so it fixes the pointwise representative of the curve. -/
theorem isACp_iff_ae_differentiableAt_memLp_integral [FiniteDimensional ℝ B]
    (hI : I.OrdConnected) (hp : 1 ≤ p) :
    IsACp p v I ↔ (∀ᵐ t ∂volume.restrict I, DifferentiableAt ℝ v t) ∧
      MemLp (deriv v) p (volume.restrict I) ∧
      ∀ a ∈ I, ∀ b ∈ I, a ≤ b → v b - v a = ∫ t in a..b, deriv v t := by
  constructor
  · intro hv
    have hd := hv.ae_differentiableAt hI hp
    exact ⟨hd, hv.memLp_deriv_of_ae_differentiable hI hp hd, fun _ ha _ hb _ ↦
      hv.sub_eq_integral_deriv_of_ae_differentiable hI hp hd ha hb⟩
  · rintro ⟨_, hm, hFTC⟩
    refine ⟨_, hm.norm, fun a ha b hb hab ↦ ?_⟩
    rw [dist_comm, dist_eq_norm, hFTC a ha b hb hab]
    exact intervalIntegral.norm_integral_le_integral_norm hab

/-- **AGS (1.1.6)** for `AC^p` curves with finite-dimensional target. -/
theorem IsACp.ae_metricDeriv_eq_norm_deriv [FiniteDimensional ℝ B] (hI : I.OrdConnected)
    (hp : 1 ≤ p) (hv : IsACp p v I) :
    ∀ᵐ t ∂volume.restrict I, metricDeriv v t = ENNReal.ofReal ‖deriv v t‖ :=
  (hv.ae_differentiableAt hI hp).mono fun _ ht ↦ metricDeriv_eq_of_hasDerivAt ht.hasDerivAt

end GradientFlows
