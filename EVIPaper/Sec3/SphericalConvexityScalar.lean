module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.Energy

/-! codex. Antigravity’s scalar A1 proof from isotropic centre inequalities, with no smoothness at positive density. -/

@[expose] public section

namespace EVIPaper.Sec3.SHKCharacterisation

open Set Filter Topology Real EVIPaper.Sec2

/-! ### 1. Exact scaling symmetry and center-defect identity for `Nfun` -/

/-- Exact scaling invariance of `Nfun d lam E`: for every `k > 0`,
`N_{lam,E}(ρ, γ) = k^d · N_{lam,E}(ρ / k^{d/2 + 1}, γ / k^{d/2})`. -/
theorem Nfun_scale (d : ℕ) (lam : ℝ) (E : ℝ → ℝ) {k ρ γ : ℝ} (hk : 0 < k) :
    Nfun d lam E (ρ, γ) =
      k ^ d * Nfun d lam E (ρ / (k ^ ((d : ℝ) / 2) * k), γ / k ^ ((d : ℝ) / 2)) := by
  set a : ℝ := k ^ ((d : ℝ) / 2)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hk _
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hk_ne : k ≠ 0 := hk.ne'
  have ha_sq : a ^ 2 = k ^ d := by
    calc
      a ^ 2 = k ^ (((d : ℝ) / 2) * 2) := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_mul hk.le]; norm_cast
      _ = k ^ (d : ℝ) := by congr 1; ring
      _ = k ^ d := Real.rpow_natCast k d
  simp only [Nfun]
  have hrat : (ρ / (a * k) / (γ / a)) ^ d = (ρ / γ) ^ d / k ^ d := by
    have h1 : ρ / (a * k) / (γ / a) = (ρ / γ) / k := by field_simp [ha_ne, hk_ne]
    rw [h1, div_pow]
  have harg : (γ / a) ^ (d + 2) / (ρ / (a * k)) ^ d = γ ^ (d + 2) / ρ ^ d := by
    have h1 : (γ / a) ^ (d + 2) = γ ^ (d + 2) / (a ^ d * a ^ 2) := by
      rw [div_pow, pow_add a d 2]
    have h2 : (ρ / (a * k)) ^ d = ρ ^ d / (a ^ d * k ^ d) := by
      rw [div_pow, mul_pow]
    rw [h1, h2, ha_sq]
    have had : a ^ d ≠ 0 := pow_ne_zero d ha_ne
    have hkd : k ^ d ≠ 0 := pow_ne_zero d hk_ne
    field_simp [had, hkd]
  have hsq : (γ / a) ^ 2 = γ ^ 2 / k ^ d := by rw [div_pow, ha_sq]
  rw [hrat, harg, hsq]
  have hkd_ne : k ^ d ≠ 0 := pow_ne_zero d hk_ne
  field_simp [hkd_ne]

/-- Exact center-defect identity linking Proposition B.5 (`nc:engine`) with `M = β I_d`
to the midpoint convexity defect of `Nfun d lam E`. -/
theorem centerDefect_eq_Nfun_midpoint (d : ℕ) (lam : ℝ) (E : ℝ → ℝ)
    {cstar α β : ℝ} (hc : 0 < cstar) (hβ : β < 1) :
    let a := Real.exp (-2 * α)
    let p12 := a / (a + 1)
    let J0 := (1 - β) ^ d
    let J12 := (1 - β * p12) ^ d
    let ρ0_ctr := cstar * a ^ 2 / J0
    let ρ12_ctr := cstar * ((a + 1) / 2) ^ 2 / J12
    let γ1 := √cstar
    let ρ1 := γ1
    let γ0 := γ1 * a
    let ρ0 := (1 - β) * γ0
    (1 / 2 : ℝ) * E ρ0_ctr * J0 + (1 / 2 : ℝ) * E cstar - E ρ12_ctr * J12
      - lam / 8 * cstar * (a - 1) ^ 2
      = (1 / 2 : ℝ) * Nfun d lam E (ρ0, γ0) + (1 / 2 : ℝ) * Nfun d lam E (ρ1, γ1)
        - Nfun d lam E ((ρ0 + ρ1) / 2, (γ0 + γ1) / 2) := by
  intro a p12 J0 J12 ρ0_ctr ρ12_ctr γ1 ρ1 γ0 ρ0
  have ha_pos : 0 < a := Real.exp_pos _
  have hγ1_pos : 0 < γ1 := Real.sqrt_pos.mpr hc
  have hγ0_pos : 0 < γ0 := mul_pos hγ1_pos ha_pos
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ
  have hγ1_sq : γ1 ^ 2 = cstar := Real.sq_sqrt hc.le
  have hrat0 : ρ0 / γ0 = 1 - β := by dsimp only [ρ0]; field_simp [hγ0_pos.ne']
  have hrat1 : ρ1 / γ1 = 1 := div_self hγ1_pos.ne'
  have hrat12 : ((ρ0 + ρ1) / 2) / ((γ0 + γ1) / 2) = 1 - β * p12 := by
    dsimp only [ρ0, ρ1, γ0, p12]
    have h1 : γ1 * a + γ1 ≠ 0 := by positivity
    have h2 : a + 1 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  have harg0 : γ0 ^ (d + 2) / ρ0 ^ d = ρ0_ctr := by
    dsimp only [ρ0_ctr, J0]
    have hρ0_eq : ρ0 ^ d = (1 - β) ^ d * γ0 ^ d := mul_pow (1 - β) γ0 d
    have hγ0_pow : γ0 ^ (d + 2) = γ0 ^ d * (cstar * a ^ 2) := by
      rw [pow_add]; congr 1; dsimp only [γ0]; rw [mul_pow, hγ1_sq]
    rw [hρ0_eq, hγ0_pow]
    have hγ0d : γ0 ^ d ≠ 0 := pow_ne_zero d hγ0_pos.ne'
    have h1βd : (1 - β) ^ d ≠ 0 := pow_ne_zero d h1β_pos.ne'
    field_simp [hγ0d, h1βd]
  have harg1 : γ1 ^ (d + 2) / ρ1 ^ d = cstar := by
    dsimp only [ρ1]
    rw [pow_add, hγ1_sq]
    have hγ1d : γ1 ^ d ≠ 0 := pow_ne_zero d hγ1_pos.ne'
    field_simp [hγ1d]
  have harg12 : ((γ0 + γ1) / 2) ^ (d + 2) / ((ρ0 + ρ1) / 2) ^ d = ρ12_ctr := by
    dsimp only [ρ12_ctr, J12]
    have hsum_pos : 0 < (γ0 + γ1) / 2 := by positivity
    have h1βp_pos : 0 < 1 - β * p12 := by
      have hp_lt : p12 < 1 := (div_lt_one (by positivity : 0 < a + 1)).2 (by linarith)
      have hp_pos : 0 < p12 := div_pos ha_pos (by positivity)
      rcases le_or_gt β 0 with hβ0 | hβ0 <;> nlinarith
    have hρ12 : (ρ0 + ρ1) / 2 = (1 - β * p12) * ((γ0 + γ1) / 2) := by
      rw [← hrat12]; field_simp [hsum_pos.ne']
    have hsq12 : ((γ0 + γ1) / 2) ^ 2 = cstar * ((a + 1) / 2) ^ 2 := by
      dsimp only [γ0]
      calc ((γ1 * a + γ1) / 2) ^ 2 = γ1 ^ 2 * ((a + 1) / 2) ^ 2 := by ring
        _ = cstar * ((a + 1) / 2) ^ 2 := by rw [hγ1_sq]
    rw [hρ12, mul_pow, pow_add, hsq12]
    have hsd : ((γ0 + γ1) / 2) ^ d ≠ 0 := pow_ne_zero d hsum_pos.ne'
    have hbd : (1 - β * p12) ^ d ≠ 0 := pow_ne_zero d h1βp_pos.ne'
    field_simp [hsd, hbd]
  simp only [Nfun]
  rw [hrat0, hrat1, hrat12, harg0, harg1, harg12, one_pow, one_mul]
  dsimp only [J0, J12]
  have hquad :
      (1 / 2 : ℝ) * (lam / 2 * γ0 ^ 2) + (1 / 2 : ℝ) * (lam / 2 * γ1 ^ 2)
        - lam / 2 * ((γ0 + γ1) / 2) ^ 2 = lam / 8 * cstar * (a - 1) ^ 2 := by
    dsimp only [γ0]
    calc (1 / 2 : ℝ) * (lam / 2 * (γ1 * a) ^ 2) + (1 / 2 : ℝ) * (lam / 2 * γ1 ^ 2)
          - lam / 2 * ((γ1 * a + γ1) / 2) ^ 2
        = lam / 8 * γ1 ^ 2 * (a - 1) ^ 2 := by ring
      _ = lam / 8 * cstar * (a - 1) ^ 2 := by rw [hγ1_sq]
  linarith

/-! ### 2. Local midpoint convexity + continuity implies global convexity -/

/-- A continuous function on `[a, b]` that is locally midpoint convex at every
interior point is globally convex on `[a, b]`. -/
theorem convexOn_Icc_of_local_midpoint {h : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn h (Icc a b))
    (hmid : ∀ s ∈ Ioo a b, ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      s - t ∈ Icc a b → s + t ∈ Icc a b → h s ≤ (h (s - t) + h (s + t)) / 2) :
    ConvexOn ℝ (Icc a b) h := by
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy u v hu hv huv
  by_cases hxy : x = y
  · subst hxy
    have h1 : u * x + v * x = x := by linear_combination huv * x
    have h2 : u * h x + v * h x = h x := by linear_combination huv * h x
    simp only [smul_eq_mul, h1, h2, le_refl]
  · suffices hkey : ∀ p q : ℝ, p ∈ Icc a b → q ∈ Icc a b → p < q →
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          h ((1 - θ) * p + θ * q) ≤ (1 - θ) * h p + θ * h q by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hu' : u = 1 - v := by linarith
        simpa [hu', smul_eq_mul] using hkey x y hx hy hlt v hv (by linarith)
      · have hv' : v = 1 - u := by linarith
        simpa [hv', smul_eq_mul, add_comm] using hkey y x hy hx hgt u hu (by linarith)
    intro p q hp hq hpq θ hθ0 hθ1
    by_contra hbad
    push Not at hbad
    let m : ℝ := (h q - h p) / (q - p)
    let w : ℝ → ℝ := fun z => h z - (h p + m * (z - p))
    have hw_cont : ContinuousOn w (Icc p q) :=
      (hcont.mono (Icc_subset_Icc hp.1 hq.2)).sub (by fun_prop)
    obtain ⟨z0, hz0_mem, hz0_max⟩ := isCompact_Icc.exists_isMaxOn ⟨p, left_mem_Icc.mpr hpq.le⟩ hw_cont
    set M : ℝ := w z0
    have hM_pos : 0 < M := by
      let z_bad : ℝ := (1 - θ) * p + θ * q
      have hz_bad_mem : z_bad ∈ Icc p q := ⟨by nlinarith, by nlinarith⟩
      have h1 : w z_bad ≤ M := hz0_max hz_bad_mem
      have h2 : w z_bad = h z_bad - ((1 - θ) * h p + θ * h q) := by
        dsimp only [w, z_bad, m]
        have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
        field_simp [hqp]; ring
      linarith
    have hwp : w p = 0 := by simp [w]
    have hwq : w q = 0 := by
      dsimp only [w, m]
      have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
      field_simp [hqp]; ring
    let S : Set ℝ := {z ∈ Icc p q | w z = M}
    have hS_ne : S.Nonempty := ⟨z0, hz0_mem, rfl⟩
    have hS_bdd : BddBelow S := ⟨p, fun _ hz => hz.1.1⟩
    have hS_closed : IsClosed S := by
      have hpre := hw_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := M))
      have hSeq : S = Icc p q ∩ w ⁻¹' {M} := by ext z; simp [S]
      rwa [hSeq]
    set s := sInf S
    have hs_mem : s ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hws : w s = M := hs_mem.2
    have hp_lt_s : p < s := lt_of_le_of_ne hs_mem.1.1 (fun h => by rw [← h, hwp] at hws; linarith)
    have hs_lt_q : s < q := lt_of_le_of_ne hs_mem.1.2 (fun h => by rw [h, hwq] at hws; linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := hmid s ⟨lt_of_le_of_lt hp.1 hp_lt_s, lt_of_lt_of_le hs_lt_q hq.2⟩
    let t : ℝ := min (δ / 2) (min ((s - p) / 2) ((q - s) / 2))
    have ht_pos : 0 < t := by
      simp only [t, lt_min_iff]; exact ⟨by linarith, by linarith, by linarith⟩
    have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hst_sub_pq : s - t ∈ Icc p q := by
      have ht1 : t ≤ (s - p) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith, by linarith⟩
    have hst_add_pq : s + t ∈ Icc p q := by
      have ht2 : t ≤ (q - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hmid_h := hδ t ⟨ht_pos, ht_lt_δ⟩
      (Icc_subset_Icc hp.1 hq.2 hst_sub_pq) (Icc_subset_Icc hp.1 hq.2 hst_add_pq)
    have hmid_w : w s ≤ (w (s - t) + w (s + t)) / 2 := by dsimp only [w]; linarith
    have hw_add : w (s + t) ≤ M := hz0_max hst_add_pq
    have hw_sub : w (s - t) < M := by
      refine lt_of_le_of_ne (hz0_max hst_sub_pq) ?_
      intro heq
      have hle : s ≤ s - t := csInf_le hS_bdd ⟨hst_sub_pq, heq⟩
      linarith
    linarith

/-- If `E` is continuous on `(0, ∞)` and `Nfun d lam E` satisfies the midpoint
inequality on all pairs in `(0, ∞)²` with BOTH ratio perturbation `≤ 1/4` AND
radius-log perturbation `|log (p.2 / q.2)| / 2 ≤ αmax` (for ANY `αmax > 0`!),
then `Nfun d lam E` is globally convex on `(0, ∞)²`. -/
theorem convexOn_Nfun_of_local_midpoint {d : ℕ} {lam αmax : ℝ} {E : ℝ → ℝ}
    (hαmax : 0 < αmax)
    (hEcont : ContinuousOn E (Ioi 0))
    (hmid : ∀ p q : ℝ × ℝ, p ∈ positiveQuadrant → q ∈ positiveQuadrant →
      |(p.1 / p.2) / (q.1 / q.2) - 1| ≤ 1 / 4 →
      |Real.log (p.2 / q.2)| / 2 ≤ αmax →
      Nfun d lam E ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ≤
        (Nfun d lam E p + Nfun d lam E q) / 2) :
    ConvexOn ℝ positiveQuadrant (Nfun d lam E) := by
  have hQ_conv : Convex ℝ positiveQuadrant := (convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))
  refine ⟨hQ_conv, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx1 : 0 < x.1 := hx.1
  have hx2 : 0 < x.2 := hx.2
  have hy1 : 0 < y.1 := hy.1
  have hy2 : 0 < y.2 := hy.2
  let γ : ℝ → ℝ × ℝ := fun s => ((1 - s) * x.1 + s * y.1, (1 - s) * x.2 + s * y.2)
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ positiveQuadrant := by
    intro s hs
    have h1 : 0 < (1 - s) * x.1 + s * y.1 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simpa using hx1
      · nlinarith [hs.2]
    have h2 : 0 < (1 - s) * x.2 + s * y.2 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simpa using hx2
      · nlinarith [hs.2]
    exact ⟨h1, h2⟩
  let h : ℝ → ℝ := fun s => Nfun d lam E (γ s)
  have hγ_cont : Continuous γ := by fun_prop
  have hN_cont : ContinuousOn (Nfun d lam E) positiveQuadrant := by
    unfold Nfun
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.pow ?_ d
      exact continuousOn_fst.div continuousOn_snd (fun z hz => (mem_Ioi.mp hz.2).ne')
    · refine hEcont.comp ?_ ?_
      · exact (continuousOn_snd.pow (d + 2)).div (continuousOn_fst.pow d)
          (fun z hz => pow_ne_zero d (mem_Ioi.mp hz.1).ne')
      · intro z hz
        exact mem_Ioi.mpr (div_pos (pow_pos (mem_Ioi.mp hz.2) _) (pow_pos (mem_Ioi.mp hz.1) _))
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    hN_cont.comp hγ_cont.continuousOn (fun s hs => hγ_mem s hs)
  have hh_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) h := by
    refine convexOn_Icc_of_local_midpoint hh_cont ?_
    intro s hs
    have hs_mem := hγ_mem s ⟨hs.1.le, hs.2.le⟩
    have hs1 : 0 < (γ s).1 := hs_mem.1
    have hs2 : 0 < (γ s).2 := hs_mem.2
    let r : ℝ → ℝ := fun u => (γ u).1 / (γ u).2
    have hr_cont : ContinuousAt r s :=
      (continuous_fst.comp hγ_cont).continuousAt.div
        (continuous_snd.comp hγ_cont).continuousAt hs2.ne'
    have hr_pos : 0 < r s := div_pos hs1 hs2
    have hcont_r : ContinuousAt (fun t : ℝ => r (s - t) / r (s + t)) 0 := by
      have h1 : ContinuousAt (fun t : ℝ => r (s - t)) 0 :=
        hr_cont.comp_of_eq (continuousAt_const.sub continuousAt_id) (by ring)
      have h2 : ContinuousAt (fun t : ℝ => r (s + t)) 0 :=
        hr_cont.comp_of_eq (continuousAt_const.add continuousAt_id) (by ring)
      exact h1.div h2 (by simpa using hr_pos.ne')
    have hcont_g : ContinuousAt (fun t : ℝ => Real.log ((γ (s - t)).2 / (γ (s + t)).2)) 0 := by
      have hγ2_cont : Continuous (fun u => (γ u).2) := continuous_snd.comp hγ_cont
      have h1 : ContinuousAt (fun t : ℝ => (γ (s - t)).2) 0 :=
        hγ2_cont.continuousAt.comp_of_eq (continuousAt_const.sub continuousAt_id) (by ring)
      have h2 : ContinuousAt (fun t : ℝ => (γ (s + t)).2) 0 :=
        hγ2_cont.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (by ring)
      have hdiv : ContinuousAt (fun t : ℝ => (γ (s - t)).2 / (γ (s + t)).2) 0 :=
        h1.div h2 (by simpa using hs2.ne')
      exact (Real.continuousAt_log (by simp [div_self hs2.ne'])).comp hdiv
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp hcont_r (1 / 4 : ℝ) (by norm_num)
    obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp hcont_g (2 * αmax) (by linarith)
    refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, ?_⟩
    intro t ht hsub hadd
    have hdist1 : |r (s - t) / r (s + t) - 1| ≤ 1 / 4 := by
      have hd := hδ1 (show dist t 0 < δ1 by
        simpa [Real.dist_eq, abs_of_pos ht.1] using lt_of_lt_of_le ht.2 (min_le_left _ _))
      rw [show r (s - 0) / r (s + 0) = 1 by simp [div_self hr_pos.ne'], Real.dist_eq] at hd
      exact hd.le
    have hdist2 : |Real.log ((γ (s - t)).2 / (γ (s + t)).2)| / 2 ≤ αmax := by
      have hd := hδ2 (show dist t 0 < δ2 by
        simpa [Real.dist_eq, abs_of_pos ht.1] using lt_of_lt_of_le ht.2 (min_le_right _ _))
      rw [show Real.log ((γ (s - 0)).2 / (γ (s + 0)).2) = 0 by simp [div_self hs2.ne'],
        Real.dist_eq, sub_zero] at hd
      linarith
    have hmid_pt : (((γ (s - t)).1 + (γ (s + t)).1) / 2,
        ((γ (s - t)).2 + (γ (s + t)).2) / 2) = γ s := by
      ext <;> dsimp only [γ] <;> ring
    have hstep := hmid (γ (s - t)) (γ (s + t)) (hγ_mem _ hsub) (hγ_mem _ hadd) hdist1 hdist2
    rwa [hmid_pt] at hstep
  have hgoal := hh_conv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have ha_eq : a = 1 - b := by linarith
  have hpt : γ (a • (0 : ℝ) + b • (1 : ℝ)) = a • x + b • y := by
    ext <;> simp [γ, ha_eq, smul_eq_mul]
  have hγ0 : γ 0 = x := by ext <;> simp [γ]
  have hγ1 : γ 1 = y := by ext <;> simp [γ]
  change h (a • (0 : ℝ) + b • (1 : ℝ)) ≤ a • h 0 + b • h 1 at hgoal
  dsimp only [h] at hgoal
  rwa [hpt, hγ0, hγ1] at hgoal

/-! ### 4. Consequences for convex `E` (no C², no `e₀ > -∞`, no `diam > π/2`, no continuity at 0) -/

/-- Every convex function `E` on `[0, ∞)` has a finite left derivative `L` at every `ρ > 0`,
and `E(ρ)/ρ ≤ L` when `E(0) = 0`. -/
theorem exists_left_deriv_of_convexOn {E : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) E)
    (hE0 : E 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ L : ℝ, HasDerivWithinAt E L (Iic ρ) ρ ∧ E ρ / ρ ≤ L := by
  let f : ℝ → ℝ := slope E ρ
  have hmono : MonotoneOn f (Ioo 0 ρ) := by
    intro x hx y hy hxy
    have h1 := hconv.secant_mono (mem_Ici.mpr hρ.le)
      (mem_Ici.mpr (mem_Ioo.mp hx).1.le) (mem_Ici.mpr (mem_Ioo.mp hy).1.le)
      (mem_Ioo.mp hx).2.ne (mem_Ioo.mp hy).2.ne hxy
    simpa [f, slope_def_field] using h1
  have hbdd : BddAbove (f '' Ioo 0 ρ) := by
    refine ⟨f (ρ + 1), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' := mem_Ioo.mp hx
    have h1 := hconv.secant_mono (mem_Ici.mpr hρ.le)
      (mem_Ici.mpr hx'.1.le) (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ ρ + 1))
      hx'.2.ne (by linarith) (by linarith [hx'.2])
    simpa [f, slope_def_field] using h1
  set L : ℝ := sSup (f '' Ioo 0 ρ)
  have hne : (f '' Ioo 0 ρ).Nonempty := ⟨f (ρ / 2), ρ / 2, ⟨half_pos hρ, half_lt_self hρ⟩, rfl⟩
  have hlim : Tendsto f (𝓝[<] ρ) (𝓝 L) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨_, ⟨x0, hx0, rfl⟩, hlt⟩ := (lt_csSup_iff hbdd hne).mp ha
      filter_upwards [Ioo_mem_nhdsLT (mem_Ioo.mp hx0).2] with x hx
      exact lt_of_lt_of_le hlt (hmono hx0 ⟨lt_trans (mem_Ioo.mp hx0).1 hx.1, hx.2⟩ hx.1.le)
    · intro b hb
      filter_upwards [Ioo_mem_nhdsLT hρ] with x hx
      exact lt_of_le_of_lt (le_csSup hbdd ⟨x, hx, rfl⟩) hb
  have hderiv : HasDerivWithinAt E L (Iic ρ) ρ := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have heq : Iic ρ \ {ρ} = Iio ρ := by ext x; simp [lt_iff_le_and_ne]
    rw [heq]; exact hlim
  refine ⟨L, hderiv, ?_⟩
  have hlow : E ρ / ρ ≤ f (ρ / 2) := by
    have h1 := hconv.secant_mono (mem_Ici.mpr hρ.le)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr (half_pos hρ).le)
      hρ.ne (half_lt_self hρ).ne (half_pos hρ).le
    have h0 : (E 0 - E ρ) / (0 - ρ) = E ρ / ρ := by rw [hE0]; field_simp [hρ.ne']; ring
    have h2 : (E 0 - E ρ) / (0 - ρ) ≤ (E (ρ / 2) - E ρ) / (ρ / 2 - ρ) := h1
    rw [h0] at h2
    simpa [f, slope_def_field] using h2
  exact hlow.trans (le_csSup hbdd ⟨ρ / 2, ⟨half_pos hρ, half_lt_self hρ⟩, rfl⟩)

/-- Automatic monotonicity `ρ ↦ (d - 1) N_{lam,E}(ρ, γ)` for any convex `E` with `E 0 = 0`. -/
theorem antitone_Nfun_of_convex {d : ℕ} (hd : 1 ≤ d) (lam : ℝ) {E : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) E) (hE0 : E 0 = 0) {γ : ℝ} (hγ : 0 < γ) :
    AntitoneOn (fun ρ : ℝ => ((d : ℝ) - 1) * Nfun d lam E (ρ, γ)) (Ioi 0) := by
  intro ρ1 hρ1 ρ2 hρ2 hle
  have hρ1' : 0 < ρ1 := mem_Ioi.mp hρ1
  have hρ2' : 0 < ρ2 := mem_Ioi.mp hρ2
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine mul_le_mul_of_nonneg_left ?_ hd1
  simp only [Nfun]
  refine sub_le_sub_right ?_ _
  let t : ℝ := (ρ1 / ρ2) ^ d
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hρ2').2 hle)
  have hu1 : γ ^ (d + 2) / ρ1 ^ d ∈ Ici (0 : ℝ) := mem_Ici.mpr (by positivity)
  have hcomb : t * (γ ^ (d + 2) / ρ1 ^ d) = γ ^ (d + 2) / ρ2 ^ d := by
    dsimp only [t]; rw [div_pow]
    have h1 : ρ1 ^ d ≠ 0 := pow_ne_zero d hρ1'.ne'
    have h2 : ρ2 ^ d ≠ 0 := pow_ne_zero d hρ2'.ne'
    field_simp [h1, h2]
  have hcv := hconv.2 (mem_Ici.mpr le_rfl) hu1 (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, hE0, mul_zero, zero_add, hcomb] at hcv
  have hm := mul_le_mul_of_nonneg_left hcv (show 0 ≤ (ρ2 / γ) ^ d by positivity)
  refine hm.trans_eq ?_
  dsimp only [t]
  have hγd : γ ^ d ≠ 0 := pow_ne_zero d hγ.ne'
  have h2d : ρ2 ^ d ≠ 0 := pow_ne_zero d hρ2'.ne'
  rw [div_pow, div_pow, div_pow]
  field_simp [hγd, h2d]

/-- Automatic right-continuity `E(0⁺) = 0` from convexity of `Nfun d lam E` on `(0, ∞)²`,
convexity of `E` on `[0, ∞)` with `E 0 = 0`, and `d ≥ 1`. -/
theorem continuousWithinAt_zero_of_Nfun_convex {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} {E : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) E) (hE0 : E 0 = 0)
    (hN : ConvexOn ℝ positiveQuadrant (Nfun d lam E)) :
    ContinuousWithinAt E (Ici (0 : ℝ)) 0 := by
  have hE_upper : ∀ c > 0, c ≤ 1 → E c ≤ E 1 * c := by
    intro c hc hc1
    have h := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one)
      (sub_nonneg.2 hc1) hc.le (by ring)
    simpa [smul_eq_mul, hE0, mul_comm] using h
  have hN_mid : ∀ s : ℝ, 0 < s →
      Nfun d lam E (s, (3 / 2 : ℝ) * s) ≤
        (1 / 2 : ℝ) * Nfun d lam E (s, s) + (1 / 2 : ℝ) * Nfun d lam E (s, 2 * s) := by
    intro s hs
    have hm := hN.2 (show (s, s) ∈ positiveQuadrant from ⟨mem_Ioi.mpr hs, mem_Ioi.mpr hs⟩)
      (show (s, 2 * s) ∈ positiveQuadrant from ⟨mem_Ioi.mpr hs, mem_Ioi.mpr (by linarith)⟩)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (s, s) + (1 / 2 : ℝ) • (s, 2 * s) = (s, (3 / 2 : ℝ) * s) := by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
    rw [hpt] at hm
    simpa only [smul_eq_mul] using hm
  obtain ⟨L1, hL1, _⟩ := exists_left_deriv_of_convexOn hconv hE0 one_pos
  have hanti : AntitoneOn (fun c => E c - L1 * c) (Ioo 0 1) := by
    intro x hx y hy hxy
    have hx' := mem_Ioo.mp hx
    have hy' := mem_Ioo.mp hy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 : slope E x y ≤ slope E x 1 := by
        rw [slope_def_field, slope_def_field]
        exact hconv.secant_mono (mem_Ici.mpr hx'.1.le) (mem_Ici.mpr hy'.1.le)
          (mem_Ici.mpr zero_le_one) hlt.ne' hx'.2.ne' hy'.2.le
      have h2 : slope E x 1 = slope E 1 x := slope_comm E x 1
      have h3 : slope E 1 x ≤ L1 := by
        have hmono : ∀ z ∈ Ioo x 1, slope E 1 x ≤ slope E 1 z := by
          intro z hz
          rw [slope_def_field, slope_def_field]
          exact hconv.secant_mono (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hx'.1.le)
            (mem_Ici.mpr (lt_trans hx'.1 hz.1).le) hx'.2.ne hz.2.ne hz.1.le
        have hlim : Tendsto (slope E 1) (𝓝[<] 1) (𝓝 L1) := by
          have h := hasDerivWithinAt_iff_tendsto_slope.mp hL1
          have heq : Iic (1 : ℝ) \ {1} = Iio 1 := by ext z; simp [lt_iff_le_and_ne]
          rwa [heq] at h
        exact ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsLT hx'.2] with z hz; exact hmono z hz)
      have h4 : (E y - E x) / (y - x) ≤ L1 := by rw [← slope_def_field]; linarith
      have hm := (div_le_iff₀ (sub_pos.2 hlt)).1 h4
      linarith
  have hbdd_up : BddAbove ((fun c => E c - L1 * c) '' Ioo 0 1) := by
    refine ⟨max (E 1) 0 - min L1 0, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hc' := mem_Ioo.mp hc
    have hu : E c ≤ E 1 * c := hE_upper c hc'.1 hc'.2.le
    have h1 : E 1 * c ≤ max (E 1) 0 := by
      rcases le_or_gt (E 1) 0 with hE1 | hE1
      · nlinarith [le_max_right (E 1) 0, hc'.1]
      · nlinarith [le_max_left (E 1) 0, hc'.2]
    have h2 : min L1 0 ≤ L1 * c := by
      rcases le_or_gt L1 0 with hL | hL
      · nlinarith [min_le_left L1 0, hc'.2]
      · nlinarith [min_le_right L1 0, hc'.1]
    linarith
  set e0val : ℝ := sSup ((fun c => E c - L1 * c) '' Ioo 0 1)
  have hne_Ioo : ((fun c => E c - L1 * c) '' Ioo 0 1).Nonempty :=
    ⟨E (1 / 2) - L1 * (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hlim_shift : Tendsto (fun c => E c - L1 * c) (𝓝[>] 0) (𝓝 e0val) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨_, ⟨c0, hc0, rfl⟩, hlt⟩ := (lt_csSup_iff hbdd_up hne_Ioo).mp ha
      filter_upwards [Ioo_mem_nhdsGT (mem_Ioo.mp hc0).1] with c hc
      exact lt_of_lt_of_le hlt (hanti ⟨hc.1, lt_trans hc.2 (mem_Ioo.mp hc0).2⟩ hc0 hc.2.le)
    · intro b hb
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
      exact lt_of_le_of_lt (le_csSup hbdd_up ⟨c, hc, rfl⟩) hb
  have hid0 : Tendsto (fun c : ℝ => c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hE_lim : Tendsto E (𝓝[>] 0) (𝓝 e0val) := by
    have hL0 : Tendsto (fun c : ℝ => L1 * c) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := L1)).mul hid0
    have hadd := hlim_shift.add hL0
    rw [add_zero] at hadd
    refine hadd.congr (fun c => by ring)
  have he0_le : e0val ≤ 0 := by
    have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), E c ≤ E 1 * c := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
      exact hE_upper c hc.1 hc.2.le
    have hlim_rhs : Tendsto (fun c : ℝ => E 1 * c) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := E 1)).mul hid0
    exact le_of_tendsto_of_tendsto hE_lim hlim_rhs h1
  have he0_ge : 0 ≤ e0val := by
    have hN_lim : ∀ k : ℝ, 0 < k →
        Tendsto (fun s : ℝ => Nfun d lam E (s, k * s)) (𝓝[>] 0) (𝓝 (k⁻¹ ^ d * e0val)) := by
      intro k hk
      have harg_gt : Tendsto (fun s : ℝ => k ^ (d + 2) * s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simpa [zero_pow two_ne_zero] using hid0.pow 2
          simpa [mul_zero] using (tendsto_const_nhds (x := k ^ (d + 2))).mul h0
        · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          exact mul_pos (pow_pos hk _) (sq_pos_of_pos hs)
      have h1 := (tendsto_const_nhds (x := k⁻¹ ^ d)).mul (hE_lim.comp harg_gt)
      have h2 : Tendsto (fun s : ℝ => lam / 2 * (k * s) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun s : ℝ => (k * s) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hk0 : Tendsto (fun s : ℝ => k * s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simpa [mul_zero] using (tendsto_const_nhds (x := k)).mul hid0
          simpa [zero_pow two_ne_zero] using hk0.pow 2
        simpa [mul_zero] using (tendsto_const_nhds (x := lam / 2)).mul h0
      have hsub := h1.sub h2
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp only [Nfun]
      have hrat : s / (k * s) = k⁻¹ := by field_simp [hs.ne', hk.ne']
      have harg : (k * s) ^ (d + 2) / s ^ d = k ^ (d + 2) * s ^ 2 := by
        rw [mul_pow, pow_add s d 2]
        have hsd : s ^ d ≠ 0 := pow_ne_zero d hs.ne'
        field_simp [hsd]
      rw [hrat, harg]; rfl
    have hL := hN_lim (3 / 2) (by norm_num)
    have hN1 : Tendsto (fun s : ℝ => Nfun d lam E (s, s)) (𝓝[>] 0) (𝓝 ((1 : ℝ)⁻¹ ^ d * e0val)) := by
      simpa only [one_mul] using hN_lim 1 one_pos
    have hR := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hN1).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hN_lim 2 (by norm_num)))
    have hineq_lim : (3 / 2 : ℝ)⁻¹ ^ d * e0val ≤
        (1 / 2 : ℝ) * ((1 : ℝ)⁻¹ ^ d * e0val) + (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ d * e0val) :=
      le_of_tendsto_of_tendsto hL hR (by
        filter_upwards [self_mem_nhdsWithin] with s hs; exact hN_mid s hs)
    have hstrict_aux : ∀ n : ℕ, 1 ≤ n →
        (2 / 3 : ℝ) ^ n < (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have h2_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [pow_succ, pow_succ]
        nlinarith
    have hstrict : (3 / 2 : ℝ)⁻¹ ^ d <
        (1 / 2 : ℝ) * (1 : ℝ)⁻¹ ^ d + (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d := by
      have hgoal := hstrict_aux d hd
      have h32 : (3 / 2 : ℝ)⁻¹ = 2 / 3 := by norm_num
      rw [h32, inv_one, one_pow, mul_one, ← one_div]
      exact hgoal
    have hcoeff : 0 < ((1 / 2 : ℝ) * (1 : ℝ)⁻¹ ^ d + (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d) -
        (3 / 2 : ℝ)⁻¹ ^ d := sub_pos.mpr hstrict
    have hmul : 0 ≤ (((1 / 2 : ℝ) * (1 : ℝ)⁻¹ ^ d + (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ d) -
        (3 / 2 : ℝ)⁻¹ ^ d) * e0val := by linarith
    exact nonneg_of_mul_nonneg_right hmul hcoeff
  have he0_eq : e0val = 0 := le_antisymm he0_le he0_ge
  rw [he0_eq] at hE_lim
  rw [ContinuousWithinAt, hE0]
  have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext x; simp [le_iff_eq_or_lt, eq_comm]
  rw [hIci, nhdsWithin_insert]
  exact tendsto_sup.mpr ⟨tendsto_pure_left.mpr (by intro s hs; simpa [hE0] using mem_of_mem_nhds hs), hE_lim⟩

/-- Isotropic center inequalities at a single rate imply local midpoint convexity
of the LMS integrand. Both the reservoir argument on SHK and the zero-reservoir
argument on HK use this change of variables. -/
theorem midpoint_Nfun_of_center_defect {d : ℕ} {lam αmax : ℝ} {E : ℝ → ℝ}
    (hdefect : ∀ cstar > 0, ∀ α β : ℝ, |α| ≤ αmax → |β| ≤ 1 / 4 →
      let a := Real.exp (-2 * α)
      let p12 := a / (a + 1)
      let J0 := (1 - β) ^ d
      let J12 := (1 - β * p12) ^ d
      let ρ0_ctr := cstar * a ^ 2 / J0
      let ρ12_ctr := cstar * ((a + 1) / 2) ^ 2 / J12
      0 ≤ (1 / 2 : ℝ) * E ρ0_ctr * J0 + (1 / 2 : ℝ) * E cstar - E ρ12_ctr * J12
          - lam / 8 * cstar * (a - 1) ^ 2)
    (p q : ℝ × ℝ) (hp : p ∈ positiveQuadrant) (hq : q ∈ positiveQuadrant)
    (hratio : |(p.1 / p.2) / (q.1 / q.2) - 1| ≤ 1 / 4)
    (hlog : |Real.log (p.2 / q.2)| / 2 ≤ αmax) :
    Nfun d lam E ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ≤
      (Nfun d lam E p + Nfun d lam E q) / 2 := by
  have hp2 : 0 < p.2 := hp.2
  have hq1 : 0 < q.1 := hq.1
  have hq2 : 0 < q.2 := hq.2
  let k : ℝ := q.1 / q.2
  have hk : 0 < k := div_pos hq1 hq2
  let a_sc : ℝ := k ^ ((d : ℝ) / 2)
  have ha_sc : 0 < a_sc := Real.rpow_pos_of_pos hk _
  let ρ0 : ℝ := p.1 / (a_sc * k)
  let γ0 : ℝ := p.2 / a_sc
  let ρ1 : ℝ := q.1 / (a_sc * k)
  let γ1 : ℝ := q.2 / a_sc
  have hρ1_eq : ρ1 = γ1 := by dsimp only [ρ1, γ1, k]; field_simp [ha_sc.ne', hq2.ne']
  have hγ1_pos : 0 < γ1 := div_pos hq2 ha_sc
  have hγ0_pos : 0 < γ0 := div_pos hp2 ha_sc
  let cstar : ℝ := γ1 ^ 2
  have hcstar : 0 < cstar := sq_pos_of_pos hγ1_pos
  let α : ℝ := -(Real.log (γ0 / γ1)) / 2
  let β : ℝ := 1 - ρ0 / γ0
  have hα_abs : |α| ≤ αmax := by
    have hγ_rat : γ0 / γ1 = p.2 / q.2 := by dsimp only [γ0, γ1]; field_simp [ha_sc.ne', hq2.ne']
    dsimp only [α]
    rw [hγ_rat, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hlog
  have hβ_abs : |β| ≤ 1 / 4 := by
    have hβ_eq : ρ0 / γ0 = (p.1 / p.2) / (q.1 / q.2) := by
      dsimp only [ρ0, γ0, k]; field_simp [ha_sc.ne', hp2.ne', hq1.ne', hq2.ne']
    dsimp only [β]; rw [hβ_eq, abs_sub_comm]; exact hratio
  have hβ_lt : β < 1 := by linarith [(abs_le.mp hβ_abs).2]
  have ha_exp : Real.exp (-2 * α) = γ0 / γ1 := by
    dsimp only [α]
    rw [show -2 * (-(Real.log (γ0 / γ1)) / 2) = Real.log (γ0 / γ1) by ring,
      Real.exp_log (div_pos hγ0_pos hγ1_pos)]
  have hd_pos := hdefect cstar hcstar α β hα_abs hβ_abs
  have hEq := centerDefect_eq_Nfun_midpoint d lam E hcstar hβ_lt (α := α)
  dsimp only at hEq hd_pos
  rw [hEq] at hd_pos
  have hsqrt_c : √cstar = γ1 := Real.sqrt_sq hγ1_pos.le
  have hγ0_eq : √cstar * Real.exp (-2 * α) = γ0 := by
    rw [hsqrt_c, ha_exp]; field_simp [hγ1_pos.ne']
  have hρ0_eq : (1 - β) * (√cstar * Real.exp (-2 * α)) = ρ0 := by
    rw [hγ0_eq]; dsimp only [β]; field_simp [hγ0_pos.ne']; ring
  have hd_pos' : 0 ≤ (1 / 2 : ℝ) * Nfun d lam E (ρ0, γ0) +
      (1 / 2 : ℝ) * Nfun d lam E (ρ1, γ1) -
      Nfun d lam E ((ρ0 + ρ1) / 2, (γ0 + γ1) / 2) := by
    rw [hρ0_eq, hγ0_eq, hsqrt_c] at hd_pos
    rwa [hρ1_eq]
  have hsp := Nfun_scale d lam E (ρ := p.1) (γ := p.2) hk
  have hsq := Nfun_scale d lam E (ρ := q.1) (γ := q.2) hk
  have hsm := Nfun_scale d lam E (ρ := (p.1 + q.1) / 2) (γ := (p.2 + q.2) / 2) hk
  have hm1 : (p.1 + q.1) / 2 / (a_sc * k) = (ρ0 + ρ1) / 2 := by dsimp only [ρ0, ρ1]; ring
  have hm2 : (p.2 + q.2) / 2 / a_sc = (γ0 + γ1) / 2 := by dsimp only [γ0, γ1]; ring
  change Nfun d lam E ((p.1 + q.1) / 2, (p.2 + q.2) / 2) =
    k ^ d * Nfun d lam E ((p.1 + q.1) / 2 / (a_sc * k), (p.2 + q.2) / 2 / a_sc) at hsm
  rw [hm1, hm2] at hsm
  have hscaled : 0 ≤ k ^ d * ((1 / 2 : ℝ) * Nfun d lam E (ρ0, γ0) +
      (1 / 2 : ℝ) * Nfun d lam E (ρ1, γ1) -
      Nfun d lam E ((ρ0 + ρ1) / 2, (γ0 + γ1) / 2)) :=
    mul_nonneg (pow_pos hk d).le hd_pos'
  change Nfun d lam E (p.1, p.2) = k ^ d * Nfun d lam E (ρ0, γ0) at hsp
  change Nfun d lam E (q.1, q.2) = k ^ d * Nfun d lam E (ρ1, γ1) at hsq
  have hp_eq : (p.1, p.2) = p := Prod.mk.eta
  have hq_eq : (q.1, q.2) = q := Prod.mk.eta
  rw [hp_eq] at hsp; rw [hq_eq] at hsq
  linarith

/-- **Main synthesis theorem (nonsmooth, arbitrary-diameter SHK-to-LMS necessity):**
If `E : [0, ∞) → ℝ` is convex with `E 0 = 0`, `d ≥ 1`, `αmax > 0` (arbitrarily small —
corresponding to any positive domain diameter!), and the shrinking-ball reservoir
center defect is nonnegative for every reservoir density `ρV > ρmin` (with left
derivative `L`), every `c_* > 0`, and every `α, β` with `|α| ≤ αmax` and `|β| ≤ 1/4`, then:
1. `slopeInf E < ⊤` (finite recession slope, WITHOUT `e₀ > -∞` or `diam > π/2`);
2. `LMSCondition d (lam + 2 * (slopeInf E).toReal) E` (WITHOUT `E ∈ C²` or `diam > π/2`);
3. `ContinuousWithinAt E (Ici 0) 0` (automatic right-continuity `E(0⁺) = 0`);
4. If `slopeZero E = (e0 : EReal)` is finite, then `lam ≤ 2 * (e0 - (slopeInf E).toReal)`. -/
theorem lmsCondition_of_shk_defect_family {d : ℕ} (hd : 1 ≤ d) {lam ρmin αmax : ℝ} {E : ℝ → ℝ}
    (hαmax : 0 < αmax)
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) E) (hE0 : E 0 = 0)
    (hdefect : ∀ ρV > ρmin, ∀ L : ℝ, HasDerivWithinAt E L (Iic ρV) ρV →
      ∀ cstar > 0, ∀ α β : ℝ, |α| ≤ αmax → |β| ≤ 1 / 4 →
        let a := Real.exp (-2 * α)
        let p12 := a / (a + 1)
        let J0 := (1 - β) ^ d
        let J12 := (1 - β * p12) ^ d
        let ρ0_ctr := cstar * a ^ 2 / J0
        let ρ12_ctr := cstar * ((a + 1) / 2) ^ 2 / J12
        0 ≤ (1 / 2 : ℝ) * E ρ0_ctr * J0 + (1 / 2 : ℝ) * E cstar - E ρ12_ctr * J12
            - (lam + 2 * L) / 8 * cstar * (a - 1) ^ 2) :
    slopeInf E < ⊤ ∧
    LMSCondition d (lam + 2 * (slopeInf E).toReal) E ∧
    ContinuousWithinAt E (Ici (0 : ℝ)) 0 ∧
    (∀ e0 : ℝ, (e0 : EReal) = slopeZero E → lam ≤ 2 * (e0 - (slopeInf E).toReal)) := by
  -- Step 1: `E'_∞ < ∞` using `c_* = 1, α = αmax > 0, β = 0` (`a0 = exp(-2 αmax) ∈ (0, 1)`).
  set a0 : ℝ := Real.exp (-2 * αmax)
  have ha0_lt1 : a0 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsq_pos : 0 < (a0 - 1) ^ 2 := sq_pos_of_neg (sub_neg.mpr ha0_lt1)
  set B : ℝ := 4 * ((1 / 2 : ℝ) * E (a0 ^ 2) + (1 / 2 : ℝ) * E 1 - E (((a0 + 1) / 2) ^ 2)) /
      (a0 - 1) ^ 2 - lam / 2
  have hL_bound : ∀ ρV > ρmin, ∀ L : ℝ, HasDerivWithinAt E L (Iic ρV) ρV → L ≤ B := by
    intro ρV hρV L hL
    have hd0 := hdefect ρV hρV L hL 1 one_pos αmax 0 (by rw [abs_of_pos hαmax]) (by norm_num)
    simp only [sub_zero, one_pow, zero_mul, div_one, one_mul, mul_one] at hd0
    have h1 : (lam + 2 * L) / 8 * (a0 - 1) ^ 2 ≤
        (1 / 2 : ℝ) * E (a0 ^ 2) + (1 / 2 : ℝ) * E 1 - E (((a0 + 1) / 2) ^ 2) := by
      dsimp only [a0]; linarith
    have h2 : (lam + 2 * L) / 8 ≤
        ((1 / 2 : ℝ) * E (a0 ^ 2) + (1 / 2 : ℝ) * E 1 - E (((a0 + 1) / 2) ^ 2)) / (a0 - 1) ^ 2 :=
      (le_div_iff₀ hsq_pos).2 h1
    dsimp only [B]
    have h3 : 4 * ((1 / 2 : ℝ) * E (a0 ^ 2) + (1 / 2 : ℝ) * E 1 - E (((a0 + 1) / 2) ^ 2)) /
        (a0 - 1) ^ 2 =
        4 * (((1 / 2 : ℝ) * E (a0 ^ 2) + (1 / 2 : ℝ) * E 1 - E (((a0 + 1) / 2) ^ 2)) /
        (a0 - 1) ^ 2) := by ring
    linarith
  have hquot_mono : ∀ {c ρ : ℝ}, 0 < c → c ≤ ρ → E c / c ≤ E ρ / ρ := by
    intro c ρ hc hle
    have hρ : 0 < ρ := lt_of_lt_of_le hc hle
    have h1 : 0 ≤ c / ρ := by positivity
    have h2 : c / ρ ≤ 1 := (div_le_one hρ).2 hle
    have hcv := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hρ.le) (sub_nonneg.2 h2) h1 (by ring)
    simp only [smul_eq_mul, hE0, mul_zero, zero_add] at hcv
    have he : c / ρ * ρ = c := by field_simp [hρ.ne']
    rw [he] at hcv
    rw [div_le_div_iff₀ hc hρ]
    have h3 := mul_le_mul_of_nonneg_right hcv hρ.le
    have he2 : c / ρ * E ρ * ρ = E ρ * c := by field_simp [hρ.ne']
    linarith
  have hslopeInf_le : slopeInf E ≤ (B : EReal) := by
    rw [slopeInf_le_coe_iff]
    intro c hc
    let ρV : ℝ := max c (max ρmin 0 + 1)
    have hρV_pos : 0 < ρV := lt_of_lt_of_le (by linarith [le_max_right ρmin 0]) (le_max_right _ _)
    have hρV_gt : ρmin < ρV := lt_of_lt_of_le (by linarith [le_max_left ρmin 0]) (le_max_right _ _)
    obtain ⟨L, hL, hq_le⟩ := exists_left_deriv_of_convexOn hconv hE0 hρV_pos
    exact (div_le_iff₀ hc).1 ((hquot_mono hc (le_max_left _ _)).trans (hq_le.trans (hL_bound ρV hρV_gt L hL)))
  have hslopeInf_lt_top : slopeInf E < ⊤ := lt_of_le_of_lt hslopeInf_le (EReal.coe_lt_top B)
  have hslopeInf_ne_bot : slopeInf E ≠ ⊥ := (bot_lt_slopeInf E).ne'
  set Einf : ℝ := (slopeInf E).toReal
  have hEinf_coe : (Einf : EReal) = slopeInf E :=
    EReal.coe_toReal hslopeInf_lt_top.ne hslopeInf_ne_bot
  -- Step 2: Local midpoint convexity of `Nfun d (lam + 2 * Einf) E`.
  have hN_mid : ∀ p q : ℝ × ℝ, p ∈ positiveQuadrant → q ∈ positiveQuadrant →
      |(p.1 / p.2) / (q.1 / q.2) - 1| ≤ 1 / 4 →
      |Real.log (p.2 / q.2)| / 2 ≤ αmax →
      Nfun d (lam + 2 * Einf) E ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ≤
        (Nfun d (lam + 2 * Einf) E p + Nfun d (lam + 2 * Einf) E q) / 2 := by
    intro p q hp hq hratio hlog
    have hforL : ∀ ρV > ρmin, ∀ L : ℝ, HasDerivWithinAt E L (Iic ρV) ρV →
        Nfun d (lam + 2 * L) E ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ≤
          (Nfun d (lam + 2 * L) E p + Nfun d (lam + 2 * L) E q) / 2 := by
      intro ρV hρV L hL
      exact midpoint_Nfun_of_center_defect (hdefect ρV hρV L hL) p q hp hq hratio hlog
    by_contra hbad
    push Not at hbad
    set gap : ℝ := Nfun d (lam + 2 * Einf) E ((p.1 + q.1) / 2, (p.2 + q.2) / 2) -
      (Nfun d (lam + 2 * Einf) E p + Nfun d (lam + 2 * Einf) E q) / 2
    have hgap_pos : 0 < gap := sub_pos.mpr hbad
    let coeff : ℝ := (p.2 - q.2) ^ 2 / 4
    let eps : ℝ := gap / (coeff + 1)
    have heps_pos : 0 < eps := div_pos hgap_pos (by positivity)
    have hlt_sup : ((Einf - eps : ℝ) : EReal) < slopeInf E := by
      rw [← hEinf_coe, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨⟨c0, hc0⟩, hc0_gt⟩ := lt_iSup_iff.1 hlt_sup
    have hc0_pos : 0 < c0 := mem_Ioi.mp hc0
    have hc0_gt' : Einf - eps < E c0 / c0 := EReal.coe_lt_coe_iff.1 hc0_gt
    let ρV : ℝ := max c0 (max ρmin 0 + 1)
    have hρV_pos : 0 < ρV := lt_of_lt_of_le (by linarith [le_max_right ρmin 0]) (le_max_right _ _)
    have hρV_gt : ρmin < ρV := lt_of_lt_of_le (by linarith [le_max_left ρmin 0]) (le_max_right _ _)
    obtain ⟨L, hL, hq_le⟩ := exists_left_deriv_of_convexOn hconv hE0 hρV_pos
    have hL_ge : Einf - eps < L := lt_of_lt_of_le hc0_gt' ((hquot_mono hc0_pos (le_max_left _ _)).trans hq_le)
    have hfor := hforL ρV hρV_gt L hL
    have hdiff :
        (Nfun d (lam + 2 * Einf) E ((p.1 + q.1) / 2, (p.2 + q.2) / 2) -
          (Nfun d (lam + 2 * Einf) E p + Nfun d (lam + 2 * Einf) E q) / 2) -
        (Nfun d (lam + 2 * L) E ((p.1 + q.1) / 2, (p.2 + q.2) / 2) -
          (Nfun d (lam + 2 * L) E p + Nfun d (lam + 2 * L) E q) / 2)
        = (Einf - L) * coeff := by
      simp only [Nfun, coeff]; ring
    have hle_gap : (Einf - L) * coeff < gap := by
      have h1 : Einf - L < eps := by linarith
      have hcoeff_nn : 0 ≤ coeff := by positivity
      have h2 : eps * coeff < gap := by
        dsimp only [eps]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < coeff + 1)]
        nlinarith
      nlinarith
    have hgap_def : gap = Nfun d (lam + 2 * Einf) E ((p.1 + q.1) / 2, (p.2 + q.2) / 2) -
        (Nfun d (lam + 2 * Einf) E p + Nfun d (lam + 2 * Einf) E q) / 2 := rfl
    linarith
  -- Step 3: Global convexity, monotonicity, right-continuity at 0, and Thm 3.13 bound.
  have hE_cont_Ioi : ContinuousOn E (Ioi 0) :=
    (hconv.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
  have hN_conv : ConvexOn ℝ positiveQuadrant (Nfun d (lam + 2 * Einf) E) :=
    convexOn_Nfun_of_local_midpoint hαmax hE_cont_Ioi hN_mid
  have hN_anti : ∀ γ : ℝ, 0 < γ →
      AntitoneOn (fun ρ : ℝ => ((d : ℝ) - 1) * Nfun d (lam + 2 * Einf) E (ρ, γ)) (Ioi 0) :=
    fun _ hγ => antitone_Nfun_of_convex hd _ hconv hE0 hγ
  have hcont0 : ContinuousWithinAt E (Ici 0) 0 :=
    continuousWithinAt_zero_of_Nfun_convex hd hconv hE0 hN_conv
  refine ⟨hslopeInf_lt_top, ⟨hN_conv, hN_anti⟩, hcont0, ?_⟩
  -- Step 4: Recover Theorem 3.13: if `e0 = slopeZero E`, then `lam ≤ 2 * (e0 - Einf)`.
  intro e0 he0
  set Lam : ℝ := lam + 2 * Einf
  have hdiag_conv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun r => E (r ^ 2) - Lam / 2 * r ^ 2) := by
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x := mem_Ioi.mp hx
    have hy' : 0 < y := mem_Ioi.mp hy
    have h := hN_conv.2 (show (x, x) ∈ positiveQuadrant from ⟨hx', hx'⟩)
      (show (y, y) ∈ positiveQuadrant from ⟨hy', hy'⟩) ha hb hab
    have hpt : a • (x, x) + b • (y, y) = (a * x + b * y, a * x + b * y) := by
      ext <;> simp [smul_eq_mul]
    have hNdiag : ∀ r > 0, Nfun d Lam E (r, r) = E (r ^ 2) - Lam / 2 * r ^ 2 := by
      intro r hr
      simp only [Nfun, div_self hr.ne', one_pow, one_mul]
      have : r ^ (d + 2) / r ^ d = r ^ 2 := by
        rw [pow_add]; field_simp [pow_ne_zero d hr.ne']
      rw [this]
    have hpos_comb : 0 < a * x + b * y := by
      rcases eq_or_lt_of_le ha with rfl | ha0
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hy'
      · nlinarith
    rw [hpt, hNdiag _ hpos_comb, hNdiag _ hx', hNdiag _ hy'] at h
    simpa [smul_eq_mul] using h
  have hIs : IsEnergyDensity E := ⟨hconv, hE0, hcont0⟩
  have hE_e0 : Tendsto (fun c : ℝ => E c / c) (𝓝[>] 0) (𝓝 e0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
      have h1 : (e0 : EReal) ≤ ((E c / c : ℝ) : EReal) := he0.trans_le (slopeZero_le_quotient E hc)
      exact lt_of_lt_of_le ha (EReal.coe_le_coe_iff.1 h1)
    · intro b hb
      have hlt : slopeZero E < (b : EReal) := by rw [← he0, EReal.coe_lt_coe_iff]; exact hb
      obtain ⟨⟨c0, hc0⟩, hc0_lt⟩ := iInf_lt_iff.1 hlt
      have hc0_lt' : E c0 / c0 < b := EReal.coe_lt_coe_iff.1 hc0_lt
      filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.mp hc0)] with c hc
      exact lt_of_le_of_lt (hIs.quotient_mono hc.1 hc.2.le) hc0_lt'
  have hid0 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbound : ∀ r : ℝ, 0 < r → Lam / 2 * r ^ 2 ≤ E (r ^ 2) := by
    intro r hr
    let f : ℝ → ℝ := fun u => E (u ^ 2) - Lam / 2 * u ^ 2
    have hsq_gt : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [zero_pow two_ne_zero] using hid0.pow 2)
        (by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); exact sq_pos_of_pos hs)
    have hf_div : Tendsto (fun s : ℝ => f s / s) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => s * (E (s ^ 2) / s ^ 2 - Lam / 2)) (𝓝[>] 0) (𝓝 0) := by
        have hsub := (hE_e0.comp hsq_gt).sub (tendsto_const_nhds (x := Lam / 2))
        simpa [zero_mul] using hid0.mul hsub
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      dsimp only [f]; field_simp [hs.ne']
    have hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have h1 := hid0.mul hf_div
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); field_simp [hs.ne']
    have hhalf_gt : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [zero_div] using hid0.div_const 2)
        (by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); exact half_pos hs)
    have hlhs : Tendsto (fun s : ℝ => (f s - f (s / 2)) / (s / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => 2 * (f s / s) - f (s / 2) / (s / 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa [mul_zero, sub_self] using
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hf_div).sub (hf_div.comp hhalf_gt)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); field_simp [hs.ne']
    have hrhs : Tendsto (fun s : ℝ => (f r - f s) / (r - s)) (𝓝[>] 0) (𝓝 (f r / r)) := by
      have hnum : Tendsto (fun s : ℝ => f r - f s) (𝓝[>] 0) (𝓝 (f r)) := by
        simpa [sub_zero] using (tendsto_const_nhds (x := f r)).sub hf_zero
      have hden : Tendsto (fun s : ℝ => r - s) (𝓝[>] 0) (𝓝 r) := by
        simpa [sub_zero] using (tendsto_const_nhds (x := r)).sub hid0
      exact hnum.div hden hr.ne'
    have hsec : ∀ᶠ s in 𝓝[>] (0 : ℝ), (f s - f (s / 2)) / (s / 2) ≤ (f r - f s) / (r - s) := by
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      have h1 : (f (s / 2) - f s) / (s / 2 - s) ≤ (f r - f s) / (r - s) :=
        hdiag_conv.secant_mono (mem_Ioi.mpr hs.1) (mem_Ioi.mpr (half_pos hs.1))
          (mem_Ioi.mpr hr) (half_lt_self hs.1).ne hs.2.ne' (by linarith [hs.1, hs.2])
      have hl : (f (s / 2) - f s) / (s / 2 - s) = (f s - f (s / 2)) / (s / 2) := by
        field_simp [hs.1.ne']; ring
      linarith
    have h0le : 0 ≤ f r / r := le_of_tendsto_of_tendsto hlhs hrhs hsec
    have hfr : 0 ≤ f r := by
      have := mul_nonneg h0le hr.le
      rwa [div_mul_cancel₀ _ hr.ne'] at this
    dsimp only [f] at hfr; linarith
  have hle_sz : ((Lam / 2 : ℝ) : EReal) ≤ slopeZero E := by
    rw [coe_le_slopeZero_iff]
    intro c hc
    have h := hbound √c (Real.sqrt_pos.mpr hc)
    rwa [Real.sq_sqrt hc.le] at h
  rw [← he0, EReal.coe_le_coe_iff] at hle_sz
  dsimp only [Lam] at hle_sz; linarith

end EVIPaper.Sec3.SHKCharacterisation
