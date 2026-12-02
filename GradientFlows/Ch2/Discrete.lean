module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 2.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.Scheme

/-!
# AGS Section 2.2: solvability of the discrete problem

* `GradientFlows.add_rpow_le` — `(a + b)^p ≤ s^{1-p} a^p + (1-s)^{1-p} b^p` (the `p`-form of the
  Cauchy-type inequality (2.2.5)).
* `GradientFlows.le_mmFunctionalP` — the lower bound (2.2.6) for `Φ(τ, u; v)`, for every `p ≥ 1` and
  every splitting parameter `s ∈ (0, 1)`.
* `GradientFlows.exists_le_mmFunctionalP` — **Lemma 2.2.1**: for `τ < τ*`, constants `A > 0`, `B`
  with `Φ(τ, u; v) ≥ A d(v,u)^p + φ_{τ*}(u*) - B d(u,u*)^p`; with `p = 2` and the book's splitting
  these are the constants of (2.2.6) and (2.2.3).
* `GradientFlows.le_moreauYosidaP` — (2.2.3); `GradientFlows.dist_rpow_le_of_mmFunctionalP_le` —
  (2.2.4); `GradientFlows.isBounded_sublevel_mmFunctionalP` — the sublevels are bounded.

Lemma 2.2.1 is stated in the book for `p = 2` and claimed for every `p` in Remark 2.2.4; here it is
proved for every real `p > 1`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

/-- **The `p`-form of the Cauchy-type inequality** (AGS (2.2.5)): for `a, b ≥ 0`, `p ≥ 1` and
`s ∈ (0, 1)`, `(a + b)^p ≤ s^{1-p} a^p + (1-s)^{1-p} b^p` (convexity of `x ↦ x^p`). -/
theorem add_rpow_le {a b p s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) (hs0 : 0 < s)
    (hs1 : s < 1) : (a + b) ^ p ≤ s ^ (1 - p) * a ^ p + (1 - s) ^ (1 - p) * b ^ p := by
  have ht0 : 0 < 1 - s := sub_pos.2 hs1
  have h := (convexOn_rpow hp).2 (x := a / s) (y := b / (1 - s)) (div_nonneg ha hs0.le)
    (div_nonneg hb ht0.le) hs0.le ht0.le (by ring)
  simp only [smul_eq_mul] at h
  rw [mul_div_cancel₀ _ hs0.ne', mul_div_cancel₀ _ ht0.ne', Real.div_rpow ha hs0.le,
    Real.div_rpow hb ht0.le] at h
  have e1 : s * (a ^ p / s ^ p) = s ^ (1 - p) * a ^ p := by
    rw [Real.rpow_sub hs0, Real.rpow_one]; ring
  have e2 : (1 - s) * (b ^ p / (1 - s) ^ p) = (1 - s) ^ (1 - p) * b ^ p := by
    rw [Real.rpow_sub ht0, Real.rpow_one]; ring
  linarith

/-- `1 / (p τ^{p-1}) = τ^{1-p} / p`. -/
theorem one_div_mul_rpow_sub_one {p τ : ℝ} (hτ : 0 < τ) :
    1 / (p * τ ^ (p - 1)) = τ ^ (1 - p) / p := by
  rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hτ.le]
  field_simp

variable {X : Type*} [PseudoMetricSpace X]

/-- **The lower bound (2.2.6)** for `Φ`, with an arbitrary splitting parameter `s ∈ (0, 1)`: if
`m ≤ φ_{τ*}(u*)`, then for all `u, v`
`Φ(τ, u; v) ≥ (τ^{1-p} - s^{1-p} τ*^{1-p})/p · d(v,u)^p + m`
`  - (1-s)^{1-p} τ*^{1-p}/p · d(u,u*)^p`. -/
theorem le_mmFunctionalP {φ : X → EReal} {p τ τs s m : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ)
    (hτs : 0 < τs) (hs0 : 0 < s) (hs1 : s < 1) {us : X}
    (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) (u v : X) :
    (((τ ^ (1 - p) - s ^ (1 - p) * τs ^ (1 - p)) / p * dist v u ^ p + m -
      (1 - s) ^ (1 - p) * τs ^ (1 - p) / p * dist u us ^ p : ℝ) : EReal) ≤
      mmFunctionalP φ p τ u v := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmv : (m : EReal) ≤ mmFunctionalP φ p τs us v := hm.trans (iInf_le _ v)
  unfold mmFunctionalP at hmv ⊢
  rcases eq_or_ne (φ v) ⊤ with htop | htop
  · rw [htop, EReal.top_add_coe]; exact le_top
  have hbot : φ v ≠ ⊥ := by
    rintro hb; rw [hb, EReal.bot_add] at hmv; exact EReal.coe_ne_bot m (le_bot_iff.1 hmv)
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmv ⊢
  -- the triangle inequality and the splitting
  have htri : dist us v ^ p ≤ s ^ (1 - p) * dist v u ^ p + (1 - s) ^ (1 - p) * dist u us ^ p := by
    calc dist us v ^ p ≤ (dist v u + dist u us) ^ p := by
          gcongr
          calc dist us v = dist v us := dist_comm _ _
            _ ≤ dist v u + dist u us := dist_triangle _ _ _
      _ ≤ _ := add_rpow_le dist_nonneg dist_nonneg hp hs0 hs1
  have hc : ∀ {d t : ℝ}, 0 < t → d / (p * t ^ (p - 1)) = t ^ (1 - p) / p * d := fun {d t} ht => by
    rw [div_eq_mul_one_div, one_div_mul_rpow_sub_one ht]; ring
  rw [hc hτs] at hmv
  rw [hc hτ]
  have hτs' : 0 ≤ τs ^ (1 - p) / p := div_nonneg (Real.rpow_nonneg hτs.le _) hp0.le
  have := mul_le_mul_of_nonneg_left htri hτs'
  rw [dist_comm u v]
  have e : τs ^ (1 - p) / p * (s ^ (1 - p) * dist v u ^ p + (1 - s) ^ (1 - p) * dist u us ^ p) =
      s ^ (1 - p) * τs ^ (1 - p) / p * dist v u ^ p +
        (1 - s) ^ (1 - p) * τs ^ (1 - p) / p * dist u us ^ p := by ring
  have e2 : (τ ^ (1 - p) - s ^ (1 - p) * τs ^ (1 - p)) / p * dist v u ^ p =
      τ ^ (1 - p) / p * dist v u ^ p - s ^ (1 - p) * τs ^ (1 - p) / p * dist v u ^ p := by ring
  rw [e] at this
  rw [e2]
  linarith

/-- **AGS Lemma 2.2.1** (for every `p > 1`): if `m ≤ φ_{τ*}(u*)` and `0 < τ < τ*`, there are
constants `A > 0` and `B ≥ 0` with `Φ(τ, u; v) ≥ A d(v,u)^p + m - B d(u,u*)^p` for all `u, v`.
They are those of `le_mmFunctionalP` with `s = (1 + τ/τ*)/2`; for `p = 2` they are the book's
`(τ* - τ)/(2τ(τ* + τ))` and `1/(τ* - τ)`. -/
theorem exists_le_mmFunctionalP {φ : X → EReal} {p τ τs m : ℝ} (hp : 1 < p) (hτ : 0 < τ)
    (hττs : τ < τs) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) :
    ∃ A > 0, ∃ B ≥ 0, ∀ u v : X,
      ((A * dist v u ^ p + m - B * dist u us ^ p : ℝ) : EReal) ≤ mmFunctionalP φ p τ u v := by
  have hτs : 0 < τs := hτ.trans hττs
  set s := (1 + τ / τs) / 2 with hs
  have hq : τ / τs < 1 := (div_lt_one hτs).2 hττs
  have hs0 : 0 < s := by have := div_pos hτ hτs; rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨(τ ^ (1 - p) - s ^ (1 - p) * τs ^ (1 - p)) / p, ?_,
    (1 - s) ^ (1 - p) * τs ^ (1 - p) / p,
    div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hτs.le _)) hp0.le,
    le_mmFunctionalP hp.le hτ hτs hs0 hs1 hm⟩
  refine div_pos (sub_pos.2 ?_) hp0
  rw [← Real.mul_rpow hs0.le hτs.le]
  refine Real.rpow_lt_rpow_of_neg hτ ?_ (by linarith)
  -- `τ < s τ*`
  rw [hs]
  have : τ / τs * τs = τ := div_mul_cancel₀ τ hτs.ne'
  nlinarith

/-- **AGS (2.2.3)**: `φ_τ(u) ≥ m - B d(u,u*)^p` with the constant `B` of
`exists_le_mmFunctionalP`. -/
theorem le_moreauYosidaP {φ : X → EReal} {p τ m A B : ℝ} (hA : 0 < A) {us : X}
    (h : ∀ u v : X, ((A * dist v u ^ p + m - B * dist u us ^ p : ℝ) : EReal) ≤
      mmFunctionalP φ p τ u v) (u : X) :
    ((m - B * dist u us ^ p : ℝ) : EReal) ≤ moreauYosidaP φ p τ u := by
  refine le_iInf fun v => le_trans (EReal.coe_le_coe_iff.2 ?_) (h u v)
  have := mul_nonneg hA.le (Real.rpow_nonneg (dist_nonneg (x := v) (y := u)) p)
  linarith

/-- **AGS (2.2.4)**: on the sublevel `{Φ(τ, u; ·) ≤ c}`, `A d(v,u)^p ≤ c - m + B d(u,u*)^p`. -/
theorem dist_rpow_le_of_mmFunctionalP_le {φ : X → EReal} {p τ m A B c : ℝ} {us : X}
    (h : ∀ u v : X, ((A * dist v u ^ p + m - B * dist u us ^ p : ℝ) : EReal) ≤
      mmFunctionalP φ p τ u v) {u v : X} (hc : mmFunctionalP φ p τ u v ≤ c) :
    A * dist v u ^ p ≤ c - m + B * dist u us ^ p := by
  have := EReal.coe_le_coe_iff.1 ((h u v).trans hc)
  linarith

/-- **AGS Lemma 2.2.1, last sentence**: for `0 < τ < τ*` with `φ_{τ*}(u*) > -∞`, the sublevels of
`Φ(τ, u; ·)` are bounded. -/
theorem isBounded_sublevel_mmFunctionalP {φ : X → EReal} {p τ τs : ℝ} (hp : 1 < p) (hτ : 0 < τ)
    (hττs : τ < τs) {us : X} (hus : ⊥ < moreauYosidaP φ p τs us) (u : X) (c : ℝ) :
    Bornology.IsBounded {v | mmFunctionalP φ p τ u v ≤ c} := by
  -- a real lower bound `m` for `φ_{τ*}(u*)`
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (m : EReal) ≤ moreauYosidaP φ p τs us := by
    induction h : moreauYosidaP φ p τs us using EReal.rec with
    | bot => rw [h] at hus; exact absurd hus (lt_irrefl _)
    | coe x => exact ⟨x, le_rfl⟩
    | top => exact ⟨0, le_top⟩
  obtain ⟨A, hA, B, -, h⟩ := exists_le_mmFunctionalP hp hτ hττs hm
  have hp0 : 0 < p := zero_lt_one.trans hp
  set K := (c - m + B * dist u us ^ p) / A
  refine (Metric.isBounded_closedBall (x := u) (r := K ^ (1 / p))).subset fun v hv => ?_
  have h1 : A * dist v u ^ p ≤ c - m + B * dist u us ^ p := dist_rpow_le_of_mmFunctionalP_le h hv
  have h2 : dist v u ^ p ≤ K := by rw [le_div_iff₀ hA]; linarith
  rw [Metric.mem_closedBall]
  calc dist v u = (dist v u ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ K ^ (1 / p) := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) h2 (by positivity)

/-! ### Existence of discrete solutions (Corollary 2.2.2) -/

section Existence

variable {X : Type*} [MetricSpace X]

/-- **AGS Remark 2.1.1, (2.1.3c)**: with `σ` the metric topology, compact sublevels give
Assumptions 2.1a, 2.1b (for every `p > 0`) and 2.1c. No lower semicontinuity is assumed: it
follows from the closedness of the sublevels. -/
theorem assumptions_of_isCompact_sublevel [Nonempty X] {φ : X → EReal} (hnb : NeverBot φ)
    (hK : ∀ c : ℝ, IsCompact (sublevel φ c)) {p : ℝ} (hp : 0 < p) :
    SeqLSCOnBounded inferInstance φ ∧ IsCoercive φ p ∧
      SeqCompactBoundedSublevels inferInstance φ := by
  have hlsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y using EReal.rec with
    | bot =>
      convert isClosed_empty
      ext x; simp [hnb x]
    | coe c => exact (hK c).isClosed
    | top =>
      convert isClosed_univ
      ext x; simp
  refine ⟨fun u x _ hu => ?_, ?_, fun u _ ⟨c, hc⟩ => ?_⟩
  · refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
    exact le_liminf_of_le (by isBoundedDefault)
      ((hu.eventually (hlsc x y hy)).mono fun n hn => hn.le)
  · refine ⟨1, one_pos, ?_⟩
    have hnn : ∀ x v : X, (0 : EReal) ≤ ((dist x v ^ p / (p * 1 ^ (p - 1)) : ℝ) : EReal) :=
      fun x v => EReal.coe_nonneg.2 (by positivity)
    by_cases hD : (dom φ).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hD
      set c := (φ x₀).toReal
      have hc : φ x₀ = c := (EReal.coe_toReal (mem_dom.1 hx₀).ne (hnb x₀)).symm
      have hx₀K : x₀ ∈ sublevel φ c := by rw [mem_sublevel, hc]
      obtain ⟨a, -, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨x₀, hx₀K⟩ (hK c)
        (hlsc.lowerSemicontinuousOn _)
      have hglob : ∀ v, φ a ≤ φ v := fun v => by
        by_cases hv : v ∈ sublevel φ c
        · exact hmin hv
        · rw [mem_sublevel, not_le] at hv
          exact (hmin hx₀K).trans (hc ▸ hv.le)
      refine ⟨x₀, lt_of_lt_of_le (bot_lt_iff_ne_bot.2 (hnb a)) (le_iInf fun v => ?_)⟩
      exact (hglob v).trans (le_add_of_nonneg_right (hnn _ _))
    · rw [not_nonempty_iff_eq_empty] at hD
      have htop : ∀ v, φ v = ⊤ := fun v => by
        by_contra h
        have : v ∈ dom φ := mem_dom.2 (lt_top_iff_ne_top.2 h)
        rw [hD] at this; exact this
      obtain ⟨x₀⟩ := ‹Nonempty X›
      refine ⟨x₀, lt_of_lt_of_le (bot_lt_top) (le_iInf fun v => ?_)⟩
      rw [mmFunctionalP, htop v, EReal.top_add_coe]
  · obtain ⟨x, -, ψ, hψ, hx⟩ := (hK c).tendsto_subseq (x := u) fun n => mem_sublevel.2 (hc n)
    exact ⟨x, ψ, hψ, hx⟩

/-- `τ < τ*(φ)` yields an admissible `τ* > τ`. -/
theorem exists_lt_of_lt_tauStar {φ : X → EReal} {p τ : ℝ} (h : ENNReal.ofReal τ < tauStar φ p) :
    ∃ τs, τ < τs ∧ ∃ us, ⊥ < moreauYosidaP φ p τs us := by
  unfold tauStar at h
  obtain ⟨τs, h⟩ := lt_iSup_iff.1 h
  obtain ⟨hτs, h⟩ := lt_iSup_iff.1 h
  obtain ⟨hus, h⟩ := lt_iSup_iff.1 h
  exact ⟨τs, (ENNReal.ofReal_lt_ofReal_iff hτs).1 h, hus⟩

/-- A real lower bound of an extended real `> -∞`. -/
theorem exists_coe_le_of_bot_lt {a : EReal} (h : ⊥ < a) : ∃ m : ℝ, (m : EReal) ≤ a := by
  induction a using EReal.rec with
  | bot => exact absurd h (lt_irrefl _)
  | coe x => exact ⟨x, le_rfl⟩
  | top => exact ⟨0, le_top⟩

/-- **AGS Corollary 2.2.2, first part**: under Assumptions 2.1a,c (2.1b is built into
`τ < τ*(φ)`), for every `0 < τ < τ*(φ)` and every `u`, `Φ(τ, u; ·)` has a minimiser. -/
theorem resolvent_nonempty {σ : TopologicalSpace X} (hσ : IsCompatibleTopology σ)
    {φ : X → EReal} (hlsc : SeqLSCOnBounded σ φ) (hcpt : SeqCompactBoundedSublevels σ φ)
    {p τ : ℝ} (hp : 1 < p) (hτ : 0 < τ) (hτφ : ENNReal.ofReal τ < tauStar φ p) (u : X) :
    (resolvent φ p τ u).Nonempty := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨τs, hττs, us, hus⟩ := exists_lt_of_lt_tauStar hτφ
  obtain ⟨m, hm⟩ := exists_coe_le_of_bot_lt hus
  obtain ⟨A, hA, B, -, hAB⟩ := exists_le_mmFunctionalP hp hτ hττs hm
  set M := moreauYosidaP φ p τ u with hMdef
  have hMbot : ((m - B * dist u us ^ p : ℝ) : EReal) ≤ M := le_moreauYosidaP hA hAB u
  rcases eq_or_ne M ⊤ with hMtop | hMtop
  · refine ⟨u, fun W => ?_⟩
    have h : M ≤ mmFunctionalP φ p τ u W := iInf_le _ W
    rw [hMtop, top_le_iff] at h
    rw [h]; exact le_top
  have hMne : M ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hMbot
  set M₀ := M.toReal
  have hM : M = M₀ := (EReal.coe_toReal hMtop hMne).symm
  -- a minimising sequence
  have hseq : ∀ n : ℕ, ∃ v, mmFunctionalP φ p τ u v < ((M₀ + 1 / (n + 1) : ℝ) : EReal) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have : M < ((M₀ + 1 / (n + 1) : ℝ) : EReal) := by
      rw [hM]; exact EReal.coe_lt_coe_iff.2 (by linarith)
    exact iInf_lt_iff.1 this
  choose v hv using hseq
  set g : ℝ → ℝ := fun d => d ^ p / (p * τ ^ (p - 1)) with hg
  have hgnn : ∀ d, 0 ≤ d → 0 ≤ g d := fun d hd =>
    div_nonneg (Real.rpow_nonneg hd _) (mul_pos hp0 (Real.rpow_pos_of_pos hτ _)).le
  have hgmono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g b := fun a b ha hab =>
    div_le_div_of_nonneg_right (Real.rpow_le_rpow ha hab hp0.le)
      (mul_pos hp0 (Real.rpow_pos_of_pos hτ _)).le
  have hΦ : ∀ w, mmFunctionalP φ p τ u w = φ w + ((g (dist u w) : ℝ) : EReal) := fun w => rfl
  -- bounds along the sequence
  have hc : ∀ n, mmFunctionalP φ p τ u (v n) ≤ ((M₀ + 1 : ℝ) : EReal) := fun n => by
    refine (hv n).le.trans (EReal.coe_le_coe_iff.2 ?_)
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith
  obtain ⟨R, hR⟩ := (isBounded_sublevel_mmFunctionalP hp hτ hττs hus u (M₀ + 1)).subset_closedBall u
  have hvR : ∀ n, dist (v n) u ≤ R := fun n => hR (hc n)
  have hSB : SeqBounded v := ⟨2 * R, fun n k => by
    have := dist_triangle_right (v n) (v k) u
    linarith [hvR n, hvR k]⟩
  have hφle : ∀ n, φ (v n) ≤ ((M₀ + 1 : ℝ) : EReal) := fun n => by
    refine le_trans ?_ (hc n)
    rw [hΦ]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (hgnn _ dist_nonneg))
  obtain ⟨x, ψ, hψ, hx⟩ := hcpt hSB ⟨M₀ + 1, hφle⟩
  refine ⟨x, fun W => le_trans ?_ (iInf_le _ W)⟩
  -- `Φ(x) ≤ M` by lower semicontinuity
  have hSBψ : SeqBounded (v ∘ ψ) := by
    obtain ⟨R', hR'⟩ := hSB; exact ⟨R', fun n k => hR' _ _⟩
  have h1 : φ x ≤ liminf (fun n => φ (v (ψ n))) atTop := hlsc hSBψ hx
  have hed : edist x u ≤ liminf (fun n => edist (v (ψ n)) u) atTop :=
    hσ.edist_le_liminf hx (letI := σ; tendsto_const_nhds)
  have hev : ∀ r, r < dist u x → ∀ᶠ n in atTop, r < dist u (v (ψ n)) := by
    intro r hr
    rcases lt_or_ge r 0 with hr0 | hr0
    · exact Eventually.of_forall fun n => hr0.trans_le dist_nonneg
    have : ENNReal.ofReal r < edist x u := by
      rw [edist_dist, dist_comm]; exact (ENNReal.ofReal_lt_ofReal_iff (hr0.trans_lt hr)).2 hr
    filter_upwards [eventually_lt_of_lt_liminf (this.trans_le hed)] with n hn
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0, dist_comm] at hn
    exact hn
  have h2 : ((g (dist u x) : ℝ) : EReal) ≤
      liminf (fun n => ((g (dist u (v (ψ n))) : ℝ) : EReal)) atTop := by
    rcases eq_or_lt_of_le (dist_nonneg (x := u) (y := x)) with h0 | hpos
    · rw [← h0]
      refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
      exact EReal.coe_le_coe_iff.2 (hgmono _ _ le_rfl dist_nonneg)
    have hcont : Tendsto (fun r => ((g r : ℝ) : EReal)) (𝓝[<] (dist u x))
        (𝓝 ((g (dist u x) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (((Real.continuousAt_rpow_const _ _ (Or.inr hp0.le)).div_const _).tendsto.mono_left
          nhdsWithin_le_nhds)
    refine le_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT hpos] with r hr
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev r hr.2] with n hn
    exact EReal.coe_le_coe_iff.2 (hgmono _ _ hr.1.le hn.le)
  have hlim : Tendsto (fun n => mmFunctionalP φ p τ u (v (ψ n))) atTop (𝓝 M) := by
    have hup : Tendsto (fun n => ((M₀ + 1 / ((ψ n : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 M) := by
      rw [hM]
      refine (continuous_coe_real_ereal.tendsto _).comp ?_
      have h0 : Tendsto (fun n => 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop
      simpa using (tendsto_const_nhds (x := M₀)).add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => iInf_le _ _) (fun n => (hv (ψ n)).le)
  calc mmFunctionalP φ p τ u x = φ x + ((g (dist u x) : ℝ) : EReal) := hΦ x
    _ ≤ liminf (fun n => φ (v (ψ n))) atTop +
        liminf (fun n => ((g (dist u (v (ψ n))) : ℝ) : EReal)) atTop := add_le_add h1 h2
    _ ≤ liminf (fun n => φ (v (ψ n)) + ((g (dist u (v (ψ n))) : ℝ) : EReal)) atTop :=
        EReal.le_liminf_add
    _ = M := hlim.liminf_eq

/-- **AGS Corollary 2.2.2, second part**: under Assumptions 2.1a,c, every partition with mesh
`< τ*(φ)` and every initial value carry a discrete solution. -/
theorem exists_isDiscreteSolution {σ : TopologicalSpace X} (hσ : IsCompatibleTopology σ)
    {φ : X → EReal} (hlsc : SeqLSCOnBounded σ φ) (hcpt : SeqCompactBoundedSublevels σ φ)
    {p : ℝ} (hp : 1 < p) (P : Partition) (hP : ENNReal.ofReal P.mesh < tauStar φ p) (U₀ : X) :
    ∃ U : ℕ → X, U 0 = U₀ ∧ IsDiscreteSolution φ p P U := by
  have h : ∀ (n : ℕ) (x : X), (resolvent φ p (P.step n) x).Nonempty := fun n x =>
    resolvent_nonempty hσ hlsc hcpt hp (P.step_pos n)
      ((ENNReal.ofReal_le_ofReal (P.step_le_mesh n)).trans_lt hP) x
  choose J hJ using h
  let U : ℕ → X := fun n => Nat.rec U₀ (fun k x => J k x) n
  exact ⟨U, rfl, fun n => hJ n (U n)⟩

end Existence

end GradientFlows
