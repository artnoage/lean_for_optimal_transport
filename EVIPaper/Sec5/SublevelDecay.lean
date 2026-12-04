module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.Convex
import Mathlib.Tactic

/-!
# Decay after entry into a strictly convex energy sublevel

codex. The metric argument for Corollary `cp:negpowers-decay`. Energies in this corollary
are finite even at singular initial measures.
-/

@[expose] public section

namespace EVIPaper.Sec5

open Set Filter Topology MeasureTheory Sec2

variable {X : Type*} [MetricSpace X] {f : X → ℝ}

/-- The regularising estimate for a global zero-curvature flow with bounded diameter. -/
theorem zeroEVI_energy_gap {S : ℝ → X → X} {D : ℝ}
    (hlsc : LowerSemicontinuous (fun x ↦ (f x : EReal)))
    (hS : IsEVIFlow (fun x ↦ (f x : EReal)) 0 univ S) (hdiam : ∀ x y : X, dist x y ≤ D)
    (x w : X) {t : ℝ} (ht : 0 < t) : f (S t x) - f w ≤ D ^ 2 / (2 * t) := by
  have h := (hS.solution x trivial).energy_le_of_startsAt (fun _ ↦ EReal.coe_ne_bot _) hlsc
    (hS.startsAt x trivial) (w := w) (EReal.coe_lt_top _) ht
  simp [expWeight] at h
  exact (sub_le_iff_le_add'.mpr h).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (hdiam x w) 2) (by positivity))

/-- Corollary 3.12 of Muratori–Savaré upgrades a trajectory contained in the sublevel.
The strengthened EVI is a full EVI on the subtype, including all its observers. -/
theorem sublevel_evi_of_convex [GeodesicSpace X] {a lam : ℝ}
    (hlsc : LowerSemicontinuous (fun x ↦ (f x : EReal)))
    (hconv : IsLamConvexBetween (fun x ↦ (f x : EReal)) lam {x | f x ≤ a})
    (v : ℝ → {x : X // f x ≤ a})
    (hv : IsEVISolution (fun x ↦ (f x : EReal)) 0 (fun r ↦ (v r : X))) :
    IsEVISolution (fun z : {x : X // f x ≤ a} ↦ (f z : EReal)) lam v := by
  refine ⟨fun _ _ ↦ EReal.coe_lt_top _, fun t ht ↦ tendsto_subtype_rng.mpr (hv.continuousOn t ht),
    hv.intervalIntegrable, ?_, Subset.rfl⟩
  intro w _ s t hs hst
  apply ms_cor_3_12_observer (fun _ ↦ EReal.coe_ne_bot _) hlsc hv (w := (w : X))
    (EReal.coe_lt_top _) _ hs hst
  intro r _
  obtain ⟨γ, hg, h₀, h₁⟩ := GeodesicSpace.exists_geodesic (v r : X) (w : X)
  exact ⟨γ, ⟨hg, h₀, h₁⟩, (hconv γ hg (h₀ ▸ (v r).property) (h₁ ▸ w.property)).endpointInequality⟩

private theorem zeroEVI_const_of_min (w : X) (hw : ∀ y, f w ≤ f y) :
    IsEVISolution (fun x ↦ (f x : EReal)) 0 (fun _ ↦ w) := by
  refine ⟨fun _ _ ↦ EReal.coe_lt_top _, continuousOn_const, fun _ _ _ _ ↦ intervalIntegrable_const,
    ?_, Subset.rfl⟩
  intro y _ s t _ hst
  simpa [EVIInequality, smul_eq_mul] using mul_le_mul_of_nonneg_left (hw y) (sub_nonneg.mpr hst.le)

/-- Two global minimisers in a sublevel of strictly positive curvature must coincide. -/
theorem eq_of_min_on_convex_sublevel [GeodesicSpace X] {a lam : ℝ} (hlam : 0 < lam)
    (hconv : IsLamConvexBetween (fun x ↦ (f x : EReal)) lam {z | f z ≤ a})
    {x w : X} (hw : f w ≤ a) (hmin : ∀ z, f w ≤ f z) (heq : f x = f w) : x = w := by
  obtain ⟨γ, hg, h₀, h₁⟩ := GeodesicSpace.exists_geodesic x w
  have hm := (hconv γ hg (h₀ ▸ heq.trans_le hw) (h₁ ▸ hw)).endpointInequality
    (EReal.coe_lt_top _) (EReal.coe_lt_top _) (1 / 2) (by constructor <;> norm_num)
  simp only [EReal.toReal_coe, EReal.coe_le_coe_iff, h₀, h₁, heq] at hm
  by_contra hne
  have hpos := mul_pos hlam (sq_pos_of_pos (dist_pos.mpr hne))
  linarith [hmin (γ (1 / 2))]

/-- The metric estimates of Corollary `cp:negpowers-decay` for one sublevel. The diameter
bound may be chosen to be any positive number bounding every pairwise distance. -/
theorem decay_after_sublevel_entry [GeodesicSpace X] {S : ℝ → X → X} {D M c lam : ℝ}
    (hlsc : LowerSemicontinuous (fun x ↦ (f x : EReal)))
    (hS : IsEVIFlow (fun x ↦ (f x : EReal)) 0 univ S) (hD : 0 < D)
    (hdiam : ∀ x y : X, dist x y ≤ D) (w : X) (hw : f w = -M) (hmin : ∀ z, f w ≤ f z)
    (hc : c < M) (hlam : 0 < lam)
    (hconv : IsLamConvexBetween (fun x ↦ (f x : EReal)) lam {z | f z ≤ -c}) (x : X) :
    let T := D ^ 2 / (2 * (M - c))
    (∀ t, T ≤ t → f (S t x) ≤ -c) ∧
      (∀ t, T ≤ t → dist (S t x) w ≤ D * Real.exp (-lam * (t - T))) ∧
      ∀ t, T < t → f (S t x) - f w ≤ lam * D ^ 2 / (2 * (Real.exp (lam * (t - T)) - 1)) := by
  intro T
  have hMc := sub_pos.mpr hc
  have hT : 0 < T := div_pos (sq_pos_of_pos hD) (by positivity)
  have hentry (t : ℝ) (ht : T ≤ t) : f (S t x) ≤ -c := by
    have ht' := hT.trans_le ht
    have hgap := zeroEVI_energy_gap hlsc hS hdiam x w ht'
    have hsize := (div_le_iff₀ (show 0 < 2 * (M - c) by positivity)).mp ht
    rw [hw] at hgap
    have := (le_div_iff₀ (show 0 < 2 * t by positivity)).mp hgap
    nlinarith
  refine ⟨hentry, ?_⟩
  let K := {z : X // f z ≤ -c}
  let y : K := ⟨S T x, hentry T le_rfl⟩
  let m : K := ⟨w, by rw [hw]; linarith⟩
  have hstay (r : ℝ) (hr : 0 < r) : f (S r y.val) ≤ -c := by
    change f (S r (S T x)) ≤ -c
    rw [← hS.semigroup r T hr.le hT.le x trivial]
    exact hentry _ (by linarith)
  let v (r : ℝ) : K := if hr : 0 < r then ⟨S r y.val, hstay r hr⟩ else y
  have hv (r : ℝ) (hr : 0 < r) : (v r : X) = S r y.val := by simp [v, hr]
  have hvsol := sublevel_evi_of_convex hlsc hconv v ((hS.solution _ trivial).congr hv)
  have hmsol := sublevel_evi_of_convex hlsc hconv (fun _ ↦ m) (zeroEVI_const_of_min w hmin)
  have hvstart : StartsAt v y := by
    apply tendsto_subtype_rng.mpr ((hS.startsAt y.val trivial).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using (hv r hr).symm
  have hmstart : StartsAt (fun _ : ℝ ↦ m) m := tendsto_const_nhds
  have hback {t : ℝ} (ht : T < t) : (v (t - T) : X) = S t x := by
    rw [hv _ (sub_pos.mpr ht)]
    change S (t - T) (S T x) = S t x
    rw [← hS.semigroup _ _ (sub_nonneg.mpr ht.le) hT.le x trivial, sub_add_cancel]
  constructor
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · simpa using hdiam (S T x) w
    have h := evi_contraction_of_startsAt hvsol hmsol hvstart hmstart (sub_pos.mpr ht)
    change dist (v (t - T) : X) w ≤ Real.exp _ * dist y.val w at h
    rw [hback ht, mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hdiam _ _) (Real.exp_pos _).le)
  · intro t ht
    let r := t - T
    have hr : 0 < r := sub_pos.mpr ht
    have h := hvsol.energy_le_of_startsAt (fun _ ↦ EReal.coe_ne_bot _)
      (hlsc.comp continuous_subtype_val) hvstart (w := m) (EReal.coe_lt_top _) hr
    change f (v r : X) ≤ f w + Real.exp (-lam * r) * dist y.val w ^ 2 / (2 * expWeight lam r) at h
    rw [show (v r : X) = S t x from hback ht] at h
    have hweight := exp_eq_one_sub_mul_expWeight lam r
    have hcancel : Real.exp (-lam * r) * Real.exp (lam * r) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hscale : Real.exp (-lam * r) / expWeight lam r = lam / (Real.exp (lam * r) - 1) := by
      apply (div_eq_div_iff (expWeight_pos _ hr).ne'
        (sub_pos.mpr ((Real.one_lt_exp_iff).mpr (mul_pos hlam hr))).ne').mpr
      nlinarith
    have hsq := pow_le_pow_left₀ dist_nonneg (hdiam y.val w) 2
    calc
      f (S t x) - f w ≤ Real.exp (-lam * r) * dist y.val w ^ 2 / (2 * expWeight lam r) :=
        sub_le_iff_le_add'.mpr h
      _ ≤ Real.exp (-lam * r) * D ^ 2 / (2 * expWeight lam r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le)
          (mul_nonneg zero_le_two (expWeight_pos _ hr).le)
      _ = lam * D ^ 2 / (2 * (Real.exp (lam * r) - 1)) := by
        calc
          _ = (Real.exp (-lam * r) / expWeight lam r) * (D ^ 2 / 2) := by ring
          _ = _ := by rw [hscale, mul_comm 2, ← div_div]; ring

end EVIPaper.Sec5
