module

/- Written by codex. -/

public import EVIPaper.Sec2.MS.Energy
public import GradientFlows.Ch4.MMEVI
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniqueness and the semigroup law for EVI solutions

Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition (2008), Corollary 4.3.3,
pp. 95–96. All times in the one-sided estimates are strictly positive. A trajectory's
initial point is specified by its right limit, as in the book.
-/

@[expose] public section

namespace GradientFlows

open EVIPaper.Sec2 Filter MeasureTheory Set Topology

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {lam : ℝ} {u w : ℝ → X}

private theorem ac_dist_sq_on_interval {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b)
    (v : X) : AbsolutelyContinuousOnInterval (fun r ↦ dist (u r) v ^ 2) a b := by
  have hd : AbsolutelyContinuousOnInterval (fun r ↦ dist (u r) v) a b :=
    (LipschitzWith.dist_left v).comp_absolutelyContinuousOnInterval hu
  simpa only [sq] using hd.fun_mul hd

private theorem continuousOn_Icc_of_ac {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b)
    (hab : a ≤ b) : ContinuousOn u (Icc a b) := by
  intro t ht
  have hd : AbsolutelyContinuousOnInterval (fun r ↦ dist (u r) (u t)) a b :=
    (LipschitzWith.dist_left (u t)).comp_absolutelyContinuousOnInterval hu
  have hc := hd.continuousOn
  rw [uIcc_of_le hab] at hc
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_self] using (hc t ht).tendsto

private theorem energy_intervalIntegrable_of_ae {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hdom : ∀ t, 0 < t → u t ∈ dom φ)
    (hac : AbsolutelyContinuousOnInterval u a b)
    (hevi : ∀ᵐ r : ℝ, 0 < r →
      1 / 2 * deriv (fun s ↦ dist (u s) (u a) ^ 2) r + lam / 2 * dist (u r) (u a) ^ 2 +
        (φ (u r)).toReal ≤ (φ (u a)).toReal) :
    IntervalIntegrable (fun r ↦ (φ (u r)).toReal) volume a b := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hu := continuousOn_Icc_of_ac hac hab
  have hm : AEMeasurable (fun s ↦ (φ (u s)).toReal) (volume.restrict (Icc a b)) :=
    (hlsc.measurable.comp_aemeasurable (hu.aemeasurable measurableSet_Icc)).ereal_toReal
  have hls : LowerSemicontinuousOn (φ ∘ u) (Icc a b) :=
    (hlsc.lowerSemicontinuousOn univ).comp hu (mapsTo_univ _ _)
  obtain ⟨z, hz, hmin⟩ := hls.exists_isMinOn (nonempty_Icc.mpr hab) isCompact_Icc
  let v := u a
  let g := fun r ↦ dist (u r) v ^ 2
  have hg : AbsolutelyContinuousOnInterval g a b := ac_dist_sq_on_interval hac v
  have hd : IntervalIntegrable (fun r ↦ (φ v).toReal - 1 / 2 * deriv g r - lam / 2 * g r)
      volume a b :=
    (intervalIntegrable_const.sub (hg.intervalIntegrable_deriv.const_mul _)).sub
      (hg.continuousOn.intervalIntegrable.const_mul _)
  refine integrable_of_le_of_le hm.aestronglyMeasurable (g₁ := fun _ ↦ (φ (u z)).toReal)
    (g₂ := fun r ↦ (φ v).toReal - 1 / 2 * deriv g r - lam / 2 * g r) ?_ ?_
    (integrable_const _) ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hd)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hh : φ (u z) ≤ φ (u r) := hmin hr
    rw [← coe_toReal_of_mem_dom hnb (hdom z (ha.trans_le hz.1)),
      ← coe_toReal_of_mem_dom hnb (hdom r (ha.trans_le hr.1))] at hh
    exact EReal.coe_le_coe_iff.mp hh
  · filter_upwards [ae_restrict_of_ae hevi, ae_restrict_mem measurableSet_Icc] with r hr hrI
    have he := hr (ha.trans_le hrI.1)
    change 1 / 2 * deriv g r + lam / 2 * g r + (φ (u r)).toReal ≤ (φ v).toReal at he
    change (φ (u r)).toReal ≤ (φ v).toReal - 1 / 2 * deriv g r - lam / 2 * g r
    linarith only [he]

/-- The locally absolutely continuous differential formulation (4.0.13) implies the integrated
EVI (4.3.5). Lower semicontinuity and the differential inequality supply the local integrability
of the energy. The exceptional set of times may depend on the observer. -/
theorem isEVISolution_of_ae_deriv_dist_sq (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hdom : ∀ t, 0 < t → u t ∈ dom φ)
    (hac : ∀ a b, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval u a b)
    (hevi : ∀ v ∈ dom φ, ∀ᵐ r : ℝ, 0 < r →
      1 / 2 * deriv (fun s ↦ dist (u s) v ^ 2) r + lam / 2 * dist (u r) v ^ 2 +
        (φ (u r)).toReal ≤ (φ v).toReal) : IsEVISolution φ lam u := by
  have henergy {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :=
    energy_intervalIntegrable_of_ae ha hab hnb hlsc hdom (hac a b ha hab) (hevi (u a) (hdom a ha))
  refine ⟨hdom, ?_, fun _ _ ha hab ↦ henergy ha hab, ?_, Subset.rfl⟩
  · intro t ht
    have hpos : 0 < t / 2 := half_pos (mem_Ioi.mp ht)
    have hle : t / 2 ≤ t + 1 := by linarith
    have h := continuousOn_Icc_of_ac (hac _ _ hpos hle) hle
    exact (h.continuousAt (Icc_mem_nhds (by linarith [mem_Ioi.mp ht]) (by linarith))).continuousWithinAt
  · intro v hv a b ha hab
    have hg := ac_dist_sq_on_interval (hac a b ha hab.le) v
    have hi := (henergy ha hab.le).add (hg.continuousOn.intervalIntegrable.const_mul (lam / 2))
    have hD := hg.intervalIntegrable_deriv.const_mul (1 / 2 : ℝ)
    have hle := intervalIntegral.integral_mono_ae_restrict hab.le (hD.add hi)
      (intervalIntegrable_const (c := (φ v).toReal)) (by
        filter_upwards [ae_restrict_of_ae (hevi v hv), ae_restrict_mem measurableSet_Icc] with r hr hrI
        have he := hr (ha.trans_le hrI.1)
        change 1 / 2 * deriv (fun s ↦ dist (u s) v ^ 2) r +
          ((φ (u r)).toReal + lam / 2 * dist (u r) v ^ 2) ≤ (φ v).toReal
        linarith only [he])
    rw [intervalIntegral.integral_add hD hi, intervalIntegral.integral_const_mul, hg.integral_deriv_eq_sub,
      intervalIntegral.integral_const, smul_eq_mul] at hle
    unfold EVIInequality
    linarith

/-- **AGS (4.0.13) and (4.0.16).** On a locally absolutely continuous curve the
integrated EVI is equivalent to membership in the effective domain at positive times
and the differential inequality for almost every time, for each fixed observer.
No bound on the energy at time zero is required. -/
theorem isEVISolution_iff_ae_deriv_dist_sq (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hac : ∀ a b, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval u a b) :
    IsEVISolution φ lam u ↔ (∀ t, 0 < t → u t ∈ dom φ) ∧
      ∀ v ∈ dom φ, ∀ᵐ r : ℝ, 0 < r →
        1 / 2 * deriv (fun s ↦ dist (u s) v ^ 2) r + lam / 2 * dist (u r) v ^ 2 +
          (φ (u r)).toReal ≤ (φ v).toReal := by
  refine ⟨fun hu ↦ ⟨hu.mem_dom, fun v hv ↦ ?_⟩,
    fun ⟨hdom, hevi⟩ ↦ isEVISolution_of_ae_deriv_dist_sq hnb hlsc hdom hac hevi⟩
  let f := fun s ↦ dist (u s) v ^ 2
  let intervals := {p : ℚ × ℚ // 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ p.2}
  have hdiff (p : intervals) : ∀ᵐ r : ℝ, r ∈ Icc (p.val.1 : ℝ) (p.val.2 : ℝ) →
      DifferentiableAt ℝ f r := by
    have hd := (ac_dist_sq_on_interval (hac _ _ p.property.1 p.property.2) v).ae_differentiableAt
    rwa [uIcc_of_le p.property.2] at hd
  filter_upwards [ae_all_iff.2 hdiff] with r hr hpos
  obtain ⟨a, ha, har⟩ := exists_rat_btwn hpos
  obtain ⟨b, hrb⟩ := exists_rat_gt r
  have hd := (hr ⟨(a, b), ha, har.le.trans hrb.le⟩ ⟨har.le, hrb.le⟩).hasDerivAt
  have hs : Tendsto (fun h : ℝ ↦ (f (r + h) - f r) / h) (𝓝[>] 0) (𝓝 (deriv f r)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have hD : upperRightDini f r = ((deriv f r : ℝ) : EReal) :=
    (EReal.tendsto_coe.mpr hs).limsup_eq
  have h := (hu.isEVISolutionDini hnb hlsc).evi v hv r hpos
  change ((1 / 2 : ℝ) : EReal) * upperRightDini f r + _ ≤ _ at h
  rw [hD, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  dsimp only [f] at h
  linarith only [h]

/-- **AGS (4.0.13) for extended-real energies.** For a locally absolutely continuous
curve the differential inequality alone forces finite energy at every positive time,
provided the effective domain contains an observer. The exceptional set can depend
on the observer. -/
theorem isEVISolution_iff_ae_deriv_dist_sq_ereal (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hD : (dom φ).Nonempty)
    (hac : ∀ a b, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval u a b) :
    IsEVISolution φ lam u ↔ ∀ v ∈ dom φ, ∀ᵐ r : ℝ, 0 < r →
      ((1 / 2 * deriv (fun s ↦ dist (u s) v ^ 2) r + lam / 2 * dist (u r) v ^ 2 : ℝ) : EReal) +
        φ (u r) ≤ φ v := by
  let D (v : X) (r : ℝ) := 1 / 2 * deriv (fun s ↦ dist (u s) v ^ 2) r + lam / 2 * dist (u r) v ^ 2
  have hcoe {v : X} {r : ℝ} (hv : v ∈ dom φ) (hr : u r ∈ dom φ) :
      (D v r : EReal) + φ (u r) ≤ φ v ↔ D v r + (φ (u r)).toReal ≤ (φ v).toReal := by
    calc _ ↔ ((D v r + (φ (u r)).toReal : ℝ) : EReal) ≤ ((φ v).toReal : EReal) := by
           rw [EReal.coe_add (D v r) (φ (u r)).toReal, coe_toReal_of_mem_dom hnb hr, coe_toReal_of_mem_dom hnb hv]
         _ ↔ _ := EReal.coe_le_coe_iff
  constructor
  · intro hu v hv
    have h := ((isEVISolution_iff_ae_deriv_dist_sq hnb hlsc hac).1 hu).2 v hv
    exact h.mono fun r hr hpos ↦ (hcoe hv (hu.mem_dom r hpos)).2 (hr hpos)
  intro hevi
  obtain ⟨w, hw⟩ := hD
  have hfin : ∀ᵐ r : ℝ, 0 < r → u r ∈ dom φ := by
    filter_upwards [hevi w hw] with r hr hpos
    have h := (hr hpos).trans_lt hw
    rw [add_comm] at h
    exact add_coe_lt_top_iff.1 h
  have hdom (T : ℝ) (hT : 0 < T) : u T ∈ dom φ := by
    have ha := half_pos hT
    have hat := half_lt_self hT
    have hcont := continuousOn_Icc_of_ac (hac _ _ ha hat.le) hat.le
    have hl := (hlsc.lowerSemicontinuousOn univ).comp hcont (mapsTo_univ _ _)
    obtain ⟨s, hs, hmin⟩ := hl.exists_isMinOn (nonempty_Icc.mpr hat.le) isCompact_Icc
    have hspos := ha.trans_le hs.1
    have hmass := ((Measure.measure_Ioo_pos volume).2 hat).ne'
    obtain ⟨a, haI, haf⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmass (p := fun r ↦ u r ∈ dom φ)
      (by filter_upwards [ae_restrict_of_ae hfin, ae_restrict_mem measurableSet_Ioo]
          with r hr hrI using hr (ha.trans hrI.1))
    have hmin_a : φ (u s) ≤ φ (u a) := hmin ⟨haI.1.le, haI.2.le⟩
    have hsf : u s ∈ dom φ := hmin_a.trans_lt (mem_dom.1 haf)
    -- At an energy minimum the integrating factor times the squared displacement cannot increase.
    let g (r : ℝ) := dist (u r) (u s) ^ 2
    let F (r : ℝ) := Real.exp (lam * r) * g r
    have hg : AbsolutelyContinuousOnInterval g s T :=
      ac_dist_sq_on_interval (hac _ _ hspos hs.2) (u s)
    have hexp : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ Real.exp (lam * r)) s T :=
      ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    have hF : AbsolutelyContinuousOnInterval F s T := hexp.fun_mul hg
    have hle : (∫ r in s..T, deriv F r) ≤ ∫ _ in s..T, (0 : ℝ) := by
      apply intervalIntegral.integral_mono_ae_restrict hs.2 hF.intervalIntegrable_deriv intervalIntegrable_const
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hevi (u s) hsf),
        ae_restrict_of_ae hg.ae_differentiableAt] with r hr he hd
      have henergy : φ (u s) ≤ φ (u r) := hmin ⟨hs.1.trans hr.1, hr.2⟩
      have h := (add_le_add (le_refl (D (u s) r : EReal)) henergy).trans (he (hspos.trans_le hr.1))
      rw [← coe_toReal_of_mem_dom hnb hsf, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      have hdg := (hd ((uIcc_of_le hs.2).symm ▸ hr)).hasDerivAt
      have hde : HasDerivAt (fun z : ℝ ↦ Real.exp (lam * z)) (Real.exp (lam * r) * lam) r := by
        simpa using ((hasDerivAt_id r).const_mul lam).exp
      change deriv F r ≤ 0
      have hder : deriv F r = (Real.exp (lam * r) * lam) * g r + Real.exp (lam * r) * deriv g r :=
        (hde.mul hdg).deriv
      rw [hder]
      have hnonpos : lam * g r + deriv g r ≤ 0 := by
        change 1 / 2 * deriv g r + lam / 2 * g r + _ ≤ _ at h
        linarith
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (lam * r)).le hnonpos]
    rw [hF.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hle
    have hzero : dist (u T) (u s) = 0 := by
      have hprod : Real.exp (lam * T) * dist (u T) (u s) ^ 2 ≤ 0 := by
        simpa [F, g] using hle
      by_contra hn
      exact (not_lt_of_ge hprod) (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hn))
    have hclosed := hlsc.isClosed_preimage (φ (u s))
    have hle' : φ (u T) ≤ φ (u s) :=
      ((Metric.inseparable_iff.2 hzero).mem_closed_iff hclosed).2 (show φ (u s) ≤ φ (u s) from le_rfl)
    exact hle'.trans_lt hsf
  apply isEVISolution_of_ae_deriv_dist_sq hnb hlsc hdom hac
  intro v hv
  exact (hevi v hv).mono fun r hr hpos ↦ (hcoe hv (hdom r hpos)).1 (hr hpos)

private theorem limsup_coe_le_of_eventually {l : Filter ℝ} {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ q > c, ∀ᶠ z in l, f z ≤ q) : limsup (fun z ↦ (f z : EReal)) l ≤ (c : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
  obtain ⟨q, hq, hqx⟩ := EReal.exists_between_coe_real hx
  exact (limsup_le_of_le (h := (h q (EReal.coe_lt_coe_iff.mp hq)).mono
    fun _ hz ↦ EReal.coe_le_coe_iff.mpr hz)).trans hqx.le

/-- **AGS (4.3.6) and (4.3.7).** Every positive time admits the two pointwise upper
bounds, even if the distance to the observer is not differentiable there. The upper
limits are taken in the extended reals. The second is the upper right Dini derivative. -/
theorem evi_oneSided_derivatives_le {W : Set X} (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolutionOn φ lam W u) {v : X} (hv : v ∈ W) {t : ℝ} (ht : 0 < t) :
    let G := fun r ↦ (1 / 2 : ℝ) * dist (u r) v ^ 2
    let bound : ℝ := (φ v).toReal - ((φ (u t)).toReal + lam / 2 * dist (u t) v ^ 2)
    limsup (fun h : ℝ ↦ (((G t - G (t - h)) / h : ℝ) : EReal)) (𝓝[>] 0) ≤ (bound : EReal) ∧
      upperRightDini G t ≤ (bound : EReal) := by
  intro G bound
  let k := fun r ↦ (φ (u r)).toReal + lam / 2 * dist (u r) v ^ 2
  have hk : LowerSemicontinuousAt k t := by
    have he : LowerSemicontinuousAt (fun r ↦ (φ (u r)).toReal) t :=
      fun _ hc ↦ hu.eventually_energy_gt hnb hlsc ht hc
    have hc : ContinuousAt u t := hu.continuousOn.continuousAt (Ioi_mem_nhds ht)
    exact he.add ((continuousAt_const.mul ((hc.dist continuousAt_const).pow 2)).lowerSemicontinuousAt)
  have both (q : ℝ) (hq : bound < q) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (G t - G (t - h)) / h ≤ q ∧ (G (t + h) - G t) / h ≤ q := by
    have hlo : (φ v).toReal - q < k t := by dsimp [bound, k] at *; linarith
    obtain ⟨a, b, ⟨hat, htb⟩, hbox⟩ := mem_nhds_iff_exists_Ioo_subset.1
      ((hk _ hlo).and (Ioi_mem_nhds ht))
    have hsec {s r : ℝ} (has : a < s) (hsr : s < r) (hrb : r < b) : (G r - G s) / (r - s) ≤ q := by
      have hs : 0 < s := (hbox ⟨has, hsr.trans hrb⟩).2
      have hI : Icc s r ⊆ Ioo a b := fun y hy ↦ ⟨has.trans_le hy.1, hy.2.trans_lt hrb⟩
      have hi : IntervalIntegrable k volume s r := by
        have hd : ContinuousOn (fun y ↦ lam / 2 * dist (u y) v ^ 2) (uIcc s r) := by
          rw [uIcc_of_le hsr.le]
          have hsub : Icc s r ⊆ Ioi (0 : ℝ) := fun _ hy ↦ hs.trans_le hy.1
          exact continuousOn_const.mul ((continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2)
        exact (hu.intervalIntegrable s r hs hsr.le).add hd.intervalIntegrable
      have hminor := intervalIntegral.integral_mono_on hsr.le
        (f := fun _ : ℝ ↦ (φ v).toReal - q) intervalIntegrable_const hi
        (fun y hy ↦ (hbox (hI hy)).1.le)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hminor
      have hE : G r - G s + (∫ y in s..r, k y) ≤ (r - s) * (φ v).toReal := hu.evi v hv s r hs hsr
      rw [div_le_iff₀ (sub_pos.mpr hsr)]
      linarith
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hat) (sub_pos.mpr htb))] with h hh
    have hx := lt_min_iff.mp hh.2
    have hleft := hsec (s := t - h) (r := t) (by linarith [hx.1]) (by linarith [hh.1]) htb
    have hright := hsec (s := t) (r := t + h) hat (by linarith [hh.1]) (by linarith [hx.2])
    exact ⟨by simpa using hleft, by simpa using hright⟩
  exact ⟨limsup_coe_le_of_eventually (fun q hq ↦ (both q hq).mono fun _ hz ↦ hz.1),
    limsup_coe_le_of_eventually (fun q hq ↦ (both q hq).mono fun _ hz ↦ hz.2)⟩

/-- The squared contraction bound on p. 96, for arbitrary prescribed initial limits. -/
theorem evi_dist_sq_le_of_startsAt (hu : IsEVISolution φ lam u) (hw : IsEVISolution φ lam w)
    {x y : X} (hx : StartsAt u x) (hy : StartsAt w y) {t : ℝ} (ht : 0 < t) :
    dist (u t) (w t) ^ 2 ≤ Real.exp (-2 * lam * t) * dist x y ^ 2 := by
  have h := pow_le_pow_left₀ dist_nonneg (evi_contraction_of_startsAt hu hw hx hy ht) 2
  rwa [mul_pow, sq (Real.exp _), ← Real.exp_add, show -lam * t + -lam * t = -2 * lam * t by ring] at h

section Flow

variable {Y : Type*} [MetricSpace Y] {ψ : Y → EReal} {S : ℝ → Y → Y}

/-- A family of EVI solutions on the closure of the finite-energy domain is a flow once
its trajectories take and approach their prescribed initial values. In particular this derives
`S (s + t) x = S s (S t x)` for all `s,t ≥ 0` by uniqueness of the shifted trajectory. -/
theorem isEVIFlow_of_solutions_on_closure
    (hsol : ∀ x ∈ closure (dom ψ), IsEVISolution ψ lam (fun t ↦ S t x))
    (hstart : ∀ x ∈ closure (dom ψ), StartsAt (fun t ↦ S t x) x)
    (hzero : ∀ x ∈ closure (dom ψ), S 0 x = x) : IsEVIFlow ψ lam (closure (dom ψ)) S := by
  have hmap (t : ℝ) (ht : 0 ≤ t) : MapsTo (S t) (closure (dom ψ)) (closure (dom ψ)) := by
    intro x hx
    rcases ht.eq_or_lt with rfl | ht
    · simpa only [hzero x hx] using hx
    · exact subset_closure ((hsol x hx).mem_dom t ht)
  refine ⟨hmap, hzero, ?_, ?_, hsol, hstart⟩
  · intro s t hs ht x hx
    rcases ht.eq_or_lt with rfl | ht
    · simp [hzero x hx]
    rcases hs.eq_or_lt with rfl | hs
    · simp [hzero _ (hmap t ht.le hx)]
    exact evi_unique ((hsol x hx).shift ht.le) (hsol _ (hmap t ht.le hx))
      ((hsol x hx).startsAt_shift ht) (hstart _ (hmap t ht.le hx)) hs
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact continuousOn_id.congr fun x hx ↦ hzero x hx
    · have hLip : LipschitzOnWith ⟨Real.exp (-lam * t), (Real.exp_pos _).le⟩ (S t) (closure (dom ψ)) :=
        LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
          evi_contraction_of_startsAt (hsol x hx) (hsol y hy) (hstart x hx) (hstart y hy) ht
      exact hLip.continuousOn

end Flow

/-- **AGS Corollary 4.3.3.** The minimizing movements from the closure of the finite-energy
domain form a contractive EVI flow. Every trajectory agrees on positive times with every
EVI solution having the same initial limit. The flow record includes its value at zero and
the semigroup law for all nonnegative times. -/
theorem exists_minimizingMovement_eviFlow {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {ψ : Y → EReal} (hlsc : LowerSemicontinuous ψ) (hnb : NeverBot ψ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases ψ lam) :
    ∃ S : ℝ → Y → Y, IsEVIFlow ψ lam (closure (dom ψ)) S ∧
      ∀ x ∈ closure (dom ψ), IsMM inferInstance ψ 2 x (fun t ↦ S t x) ∧
        ∀ v, IsEVISolution ψ lam v → StartsAt v x → EqOn v (fun t ↦ S t x) (Ioi 0) := by
  classical
  let S (t : ℝ) (x : Y) := if hx : x ∈ closure (dom ψ) then
    (exists_isMM_isEVISolution_of_closure hlsc hnb hconv hx).choose t else x
  have hdata (x : Y) (hx : x ∈ closure (dom ψ)) :
      S 0 x = x ∧ IsMM inferInstance ψ 2 x (fun t ↦ S t x) ∧
        IsEVISolution ψ lam (fun t ↦ S t x) ∧ StartsAt (fun t ↦ S t x) x := by
    simpa only [S, hx, ↓reduceDIte] using
      (exists_isMM_isEVISolution_of_closure hlsc hnb hconv hx).choose_spec
  have hflow := isEVIFlow_of_solutions_on_closure (fun x hx ↦ (hdata x hx).2.2.1)
    (fun x hx ↦ (hdata x hx).2.2.2) (fun x hx ↦ (hdata x hx).1)
  refine ⟨S, hflow, fun x hx ↦ ⟨(hdata x hx).2.1, ?_⟩⟩
  intro v hv hstart t ht
  exact evi_unique hv (hflow.solution x hx) hstart (hflow.startsAt x hx) ht

/-- Every family in Corollary 4.2.5 converges uniformly on bounded time intervals to the
flow of Corollary 4.3.3. Initial energies may diverge when the initial point lies on the
boundary of the finite-energy domain. -/
theorem IsEVIFlow.tendstoUniformlyOn_interp {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {ψ : Y → EReal} (hlsc : LowerSemicontinuous ψ) (hnb : NeverBot ψ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases ψ lam) {S : ℝ → Y → Y}
    (hS : IsEVIFlow ψ lam (closure (dom ψ)) S) {x : Y} {Ps : ℕ → Partition}
    (hPs : Tendsto (fun k ↦ (Ps k).mesh) atTop (𝓝 0)) {Us : ℕ → ℕ → Y}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution ψ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom ψ))
    (hstart : Tendsto (fun k ↦ Us k 0) atTop (𝓝 x)) (T : ℝ) :
    TendstoUniformlyOn (fun k ↦ (Ps k).interp (Us k)) (fun t ↦ S t x) atTop (Icc 0 T) := by
  have hx := isClosed_closure.mem_of_tendsto hstart (hUs.mono fun _ hk ↦ hk.2)
  obtain ⟨v, hv⟩ := tendstoUniformlyOn_interp_of_closure hlsc hnb hconv hPs hUs hstart
  have hpt (t : ℝ) (ht : 0 ≤ t) := (hv t).tendsto_at (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  obtain ⟨hvE, hv₀⟩ :=
    isEVISolution_of_tendsto_interp_of_closure hlsc hnb hconv hPs hUs hstart hpt
  apply (hv T).congr_right
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hpos
  · have hlim := hpt 0 le_rfl
    simp only [Partition.interp_zero] at hlim
    exact (tendsto_nhds_unique hlim hstart).trans (hS.map_zero x hx).symm
  · exact evi_unique hvE (hS.solution x hx) hv₀ (hS.startsAt x hx) hpos

end GradientFlows
