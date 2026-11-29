module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicMaps
public import EVIPaper.Found.E.BackwardHopfLaxFlow
public import EVIPaper.Found.G.HopfLaxContactTarget
import Mathlib.Tactic

/-!
# Characteristics from an interior contact to an earlier time

codex, 2026-11-21. The unique earlier minimizer is also a contact point, and
the original point maximizes the reverse step. All statements include time
zero when the characteristic factor is positive.
-/

@[expose] public section

namespace EVIPaper

open Real Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared radius times the squared overlap of the characteristic target is the
square of its real factor. -/
theorem hopfLaxCharGrowth_sq_mul_cos_sq {τ a : ℝ} (p x : E)
    (hf : 0 < hopfLaxCharFactor τ a) :
    hopfLaxCharGrowth τ a p ^ 2 * hopfLaxCos (dist x (hopfLaxCharTarget τ a p x)) ^ 2 =
      hopfLaxCharFactor τ a ^ 2 := by
  let w := (τ / hopfLaxCharFactor τ a) • p
  have hs : dist x (hopfLaxCharTarget τ a p x) = ‖radialArctan w‖ := by
    rw [dist_comm, dist_eq_norm, hopfLaxCharTarget, add_sub_cancel_left]
  rw [hopfLaxCharGrowth_sq, hs, hopfLaxCos, min_eq_left (norm_radialArctan_lt w).le,
    norm_radialArctan, cos_sq_arctan, show ‖w‖ = |τ / hopfLaxCharFactor τ a| * ‖p‖ by
      simp only [w, norm_smul, Real.norm_eq_abs], mul_pow, sq_abs, div_pow]
  have hpos : 0 < 1 + τ ^ 2 / hopfLaxCharFactor τ a ^ 2 * ‖p‖ ^ 2 := by positivity
  field_simp [hf.ne', hpos.ne']

/-- The contact and radius identities for one backward-in-physical-time characteristic. -/
structure IsEarlierHopfLaxCharacteristic (s t : ℝ) (u v : E → EReal) (x y : E) (q : ℝ) :
    Prop where
  argmin_eq : forwardHopfLaxArgmin (s - t) (forwardHopfLax t u) x = {y}
  contact : y ∈ hopfLaxContactSet t u v
  reverse_mem : x ∈ backwardHopfLaxArgmax (s - t) (backwardHopfLax (1 - s) v) y
  finite : forwardHopfLax t u y = ((forwardHopfLax t u y).toReal : EReal)
  short : dist x y < π / 2
  sourceFactor_pos : 0 < hopfLaxCharFactor (s - t) (forwardHopfLax t u y).toReal
  growth_pos : 0 < q
  product : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal *
      hopfLaxCharFactor (s - t) (forwardHopfLax t u y).toReal = hopfLaxCos (dist x y) ^ 2
  growth_sq : q ^ 2 = hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal /
      hopfLaxCharFactor (s - t) (forwardHopfLax t u y).toReal

private theorem earlier_reverse_contact {s t : ℝ} (ht : 0 ≤ t) (hts : t < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (hv : ∀ z, v z ≤ ((1 / 2 : ℝ) : EReal)) (huv : v ≤ forwardHopfLax 1 u) {x y : E} {a b : ℝ}
    (hx : x ∈ hopfLaxContactSet s u v) (hb : forwardHopfLax s u x = (b : EReal))
    (ha : forwardHopfLax t u y = (a : EReal)) (hA : 0 < 1 - 2 * (s - t) * b)
    (hprod : (1 - 2 * (s - t) * b) * (1 + 2 * (s - t) * a) = hopfLaxCos (dist x y) ^ 2) :
    y ∈ hopfLaxContactSet t u v ∧
      x ∈ backwardHopfLaxArgmax (s - t) (backwardHopfLax (1 - s) v) y := by
  have hσ := sub_pos.mpr hts
  have hsrc : (-(backwardHopfLax (1 - s) v)) x = ((-b : ℝ) : EReal) := by
    rw [Pi.neg_apply, mem_hopfLaxContactSet.mp hx, hb, EReal.coe_neg]
  have hk : hopfLaxKernel (s - t) (hopfLaxCos (dist y x))
      ((-(backwardHopfLax (1 - s) v)) x) = ((-a : ℝ) : EReal) := by
    rw [hsrc, dist_comm y x]
    apply (hopfLaxKernel_coe_eq_iff hσ (show 0 < 1 + 2 * (s - t) * -b by linarith) _ _).mpr
    linarith only [hprod]
  have horder := backwardHopfLax_le_forwardHopfLax ⟨ht, (hts.trans hs').le⟩ hu huv y
  rw [backwardHopfLax_between ht hts hs'.le v hv, backwardHopfLax, ha] at horder
  have hstep : forwardHopfLax (s - t) (-(backwardHopfLax (1 - s) v)) y = ((-a : ℝ) : EReal) := by
    apply le_antisymm ((forwardHopfLax_le_kernel hσ _ _ x).trans_eq hk)
    simpa only [EReal.coe_neg] using EReal.neg_le.mp horder
  constructor
  · rw [mem_hopfLaxContactSet, backwardHopfLax_between ht hts hs'.le v hv, backwardHopfLax, hstep,
      EReal.coe_neg, neg_neg, ha]
  · exact (mem_forwardHopfLaxArgmin_of_pos hσ).mpr (hk.trans hstep.symm)

/-- The noncollapsed characteristic to an earlier time satisfies the signed target formula,
two-sided optimality, contact propagation and the radius quotient in LMS23 (4.43)–(4.44).
Lower semicontinuity of the original source is needed only at the initial endpoint. -/
theorem hopfLaxCharacteristic_earlier [FiniteDimensional ℝ E] {s t : ℝ}
    (ht : 0 ≤ t) (hts : t < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (hls : t = 0 → LowerSemicontinuous u)
    (huv : v ≤ forwardHopfLax 1 u) {x : E} (hx : x ∈ hopfLaxContactSet s u v)
    (hA : 0 < hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal) :
    IsEarlierHopfLaxCharacteristic s t u v x (hopfLaxCharacteristicMap s t u x)
      (hopfLaxCharacteristicGrowth s t u x) := by
  let w (z : E) := (forwardHopfLax s u z).toReal
  let p := hopfLaxContactGradient s u x
  let y := hopfLaxCharacteristicMap s t u x
  let q := hopfLaxCharacteristicGrowth s t u x
  have hs := ht.trans_lt hts
  have hσ := sub_pos.mpr hts
  have hsign : t - s = -(s - t) := by ring
  have hfactor : hopfLaxCharFactor (t - s) (w x) = 1 - 2 * (s - t) * w x := by
    rw [hopfLaxCharFactor, hsign]
    ring
  have hA' : 0 < 1 - 2 * (s - t) * w x := hfactor ▸ hA
  have hval (z : E) : forwardHopfLax s u z = (w z : EReal) := by
    obtain ⟨hn, hb⟩ := forwardHopfLax_ne_top_and_ne_bot hs hs' hu z
    exact (EReal.coe_toReal hn hb).symm
  have hw (z : E) : forwardHopfLax (s - t) (forwardHopfLax t u) z = (w z : EReal) :=
    (congrFun (forwardHopfLax_between ht hts hs'.le u hu) z).symm.trans (hval z)
  have hv (z : E) : v z ≤ ((1 / 2 : ℝ) : EReal) :=
    (huv z).trans (by simpa only [mul_one] using forwardHopfLax_le_cap zero_lt_one u z)
  have hp : HasGradientAt w p x :=
    (hopfLaxContactGradient_spec hs hs' le_rfl le_rfl hu
      (fun z ↦ by simpa only [neg_div, EReal.coe_neg, neg_neg] using hv z) huv hx).2.1
  have hcap : forwardHopfLax s u x < ((1 / (2 * (s - t)) : ℝ) : EReal) := by
    rw [hval, EReal.coe_lt_coe_iff]
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [hA']
  have hsingle : forwardHopfLaxArgmin (s - t) (forwardHopfLax t u) x = {y} := by
    apply eq_singleton_iff_nonempty_unique_mem.mpr
    refine ⟨(forwardHopfLax_between_argmin ht hts hs' hu hls x hcap).1, fun z hz ↦ ?_⟩
    rw [show y = x + radialArctan ((-(s - t) / (1 - 2 * (s - t) * w x)) • p) by
      change x + radialArctan (((t - s) / hopfLaxCharFactor (t - s) (w x)) • p) = _
      rw [hfactor, hsign]]
    exact forwardHopfLax_target_of_hasGradientAt hσ hw hp hA' hz
  have hy : y ∈ forwardHopfLaxArgmin (s - t) (forwardHopfLax t u) x := hsingle ▸ mem_singleton y
  obtain ⟨a, ha, hd, hshort, hprod⟩ := forwardHopfLaxArgmin_regular_of_slack hσ (hw x) hA' hy
  have har : (forwardHopfLax t u y).toReal = a := by rw [ha, EReal.toReal_coe]
  obtain ⟨hcontact, hreverse⟩ :=
    earlier_reverse_contact ht hts hs' hu hv huv hx (hval x) ha hA' hprod
  have hq : q ^ 2 * hopfLaxCos (dist x y) ^ 2 = hopfLaxCharFactor (t - s) (w x) ^ 2 :=
    hopfLaxCharGrowth_sq_mul_cos_sq p x hA
  refine ⟨hsingle, hcontact, hreverse, har ▸ ha, hshort, ?_,
    hopfLaxCharGrowth_pos p hA, ?_, ?_⟩
  · change 0 < 1 + 2 * (s - t) * (forwardHopfLax t u y).toReal
    rwa [har]
  · change hopfLaxCharFactor (t - s) (w x) * hopfLaxCharFactor (s - t) _ =
      hopfLaxCos (dist x y) ^ 2
    rw [hfactor, show hopfLaxCharFactor (s - t) (forwardHopfLax t u y).toReal =
      1 + 2 * (s - t) * a by rw [hopfLaxCharFactor, har]]
    exact hprod
  · change q ^ 2 = hopfLaxCharFactor (t - s) (w x) / hopfLaxCharFactor (s - t) _
    rw [har, hfactor, hopfLaxCharFactor]
    apply (eq_div_iff hd.ne').mpr
    rw [hfactor, ← hprod] at hq
    apply (mul_right_cancel₀ hA'.ne')
    linarith only [hq]

end EVIPaper
