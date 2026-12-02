module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.APriori
public import GradientFlows.Ch2.DiscreteGronwall

/-!
# AGS Lemma 3.2.2: the a priori bounds (3.2.6)–(3.2.7)

For every real `p > 1`:

* `GradientFlows.young_step` — the Young inequality used for (3.2.9);
* `GradientFlows.discrete_energy_sum` — (3.2.8);
* `GradientFlows.dist_rpow_le_apriori` — **(3.2.6)**, the distance bound, via the discrete Gronwall
  lemma `GradientFlows.discrete_gronwall_implicit` (3.2.4);
* `GradientFlows.discrete_energy_le` — (3.2.6), the energy bound;
* `GradientFlows.dist_deGiorgiInterp_rpow_le` — **(3.2.7)** with the power `|τ|^{p-1}`: the book's
  `p`-form (3.2.19) claims `|τ|`, which fails for `1 < p < 2` (see the errata).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]


/-- Young's inequality in the form used for (3.2.9): for `p > 1`, `x, d ≥ 0`, `s > 0`,
`p x^{p-1} d ≤ (p-1) s x^p + s^{1-p} d^p`. -/
theorem young_step {p x d s : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hd : 0 ≤ d) (hs : 0 < s) :
    p * x ^ (p - 1) * d ≤ (p - 1) * s * x ^ p + s ^ (1 - p) * d ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set q := p.conjExponent with hqdef
  have hpq : q.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hq : q = p / (p - 1) := rfl
  have hq0 : 0 < q := by rw [hq]; positivity
  have hY := Real.young_inequality_of_nonneg (a := s ^ (1 / q) * x ^ (p - 1))
    (b := s ^ (-(1 / q)) * d) (by positivity) (by positivity) hpq
  have hab : s ^ (1 / q) * x ^ (p - 1) * (s ^ (-(1 / q)) * d) = x ^ (p - 1) * d := by
    rw [Real.rpow_neg hs.le]; field_simp
  have ha : (s ^ (1 / q) * x ^ (p - 1)) ^ q = s * x ^ p := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hs.le,
      ← Real.rpow_mul hx, one_div_mul_cancel hq0.ne', Real.rpow_one, hq]
    congr 2; field_simp
  have hb : (s ^ (-(1 / q)) * d) ^ p = s ^ (1 - p) * d ^ p := by
    rw [Real.mul_rpow (by positivity) hd, ← Real.rpow_mul hs.le, hq]
    congr 2; field_simp; ring
  rw [hab, ha, hb] at hY
  have hpq' : p / q = p - 1 := by rw [hq]; field_simp
  have := mul_le_mul_of_nonneg_left hY hp0.le
  calc p * x ^ (p - 1) * d = p * (x ^ (p - 1) * d) := by ring
    _ ≤ p * (s * x ^ p / q + s ^ (1 - p) * d ^ p / p) := this
    _ = p / q * s * x ^ p + s ^ (1 - p) * d ^ p := by field_simp
    _ = (p - 1) * s * x ^ p + s ^ (1 - p) * d ^ p := by rw [hpq']

/-- The lower bound (3.2.10): `φ(v) ≥ m - c(τs) d(u*, v)^p` on `D(φ)`. -/
theorem sub_le_toReal_of_coercive {φ : X → EReal} (hnb : NeverBot φ) {p τs m : ℝ} (hτs : 0 < τs)
    {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) {v : X} (hv : v ∈ dom φ) :
    m - coeffP p τs * dist us v ^ p ≤ (φ v).toReal := by
  have h : (m : EReal) ≤ mmFunctionalP φ p τs us v := hm.trans (iInf_le _ v)
  rw [mmFunctionalP_eq_coe hnb hτs hv, EReal.coe_le_coe_iff] at h
  linarith

/-- (3.2.8), summed minimality: `φ(U^n) + ∑_{k<n} c(τ_{k+1}) d(U^k, U^{k+1})^p ≤ φ(U^0)`. -/
theorem discrete_energy_sum {φ : X → EReal} (hnb : NeverBot φ) {p : ℝ} (hp : 0 < p)
    {P : Partition} {U : ℕ → X} (hU : IsDiscreteSolution φ p P U) (h0 : U 0 ∈ dom φ) (n : ℕ) :
    (φ (U n)).toReal + ∑ k ∈ Finset.range n, coeffP p (P.step k) * dist (U k) (U (k + 1)) ^ p ≤
      (φ (U 0)).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := toReal_add_le_of_mem_resolvent hnb (P.step_pos n) (hU n)
      (hU.mem_dom hnb h0 (n + 1)) (hU.mem_dom hnb h0 n)
    rw [dist_self, Real.zero_rpow hp.ne', mul_zero, add_zero] at h
    rw [Finset.sum_range_succ]
    simp only [coeffP] at ih ⊢
    linarith

/-- The rate `α = 2(p-1) 2^{1/(p-1)}/τs` of the Gronwall estimate (3.2.9); `4/τs` for `p = 2`. -/
noncomputable def aprioriRate (p τs : ℝ) : ℝ := 2 * (p - 1) * (2 ^ (1 / (p - 1)) / τs)

/-- **AGS Lemma 3.2.2, (3.2.6), distance bound** (every `p > 1`): if `α |τ| ≤ 1/2`, then
`d(U^n, u*)^p ≤ 2A e^{2α t_n}` with `A = 2 d(U^0, u*)^p + p τs^{p-1}(φ(U^0) - m)`.
The book's condition `|τ| ≤ τ*/8` is `α |τ| ≤ 1/2` for `p = 2`. -/
theorem dist_rpow_le_apriori {φ : X → EReal} (hnb : NeverBot φ) {p τs m : ℝ} (hp : 1 < p)
    (hτs : 0 < τs) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) {P : Partition}
    (hmesh : aprioriRate p τs * P.mesh ≤ 1 / 2) {U : ℕ → X} (hU : IsDiscreteSolution φ p P U)
    (h0 : U 0 ∈ dom φ) (n : ℕ) :
    dist (U n) us ^ p ≤ 2 * (2 * dist (U 0) us ^ p + p * τs ^ (p - 1) * ((φ (U 0)).toReal - m)) *
      Real.exp (2 * aprioriRate p τs * P.t n) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set lam := 2 ^ (1 / (p - 1)) / τs with hlam
  have hlam0 : 0 < lam := by positivity
  set α := aprioriRate p τs with hα
  have hαlam : α = 2 * (p - 1) * lam := rfl
  have hα0 : 0 ≤ α := by rw [hαlam]; exact mul_nonneg (by linarith) hlam0.le
  set a : ℕ → ℝ := fun k => dist (U k) us ^ p
  have ha0 : ∀ k, 0 ≤ a k := fun k => Real.rpow_nonneg dist_nonneg _
  set c := fun k => coeffP p (P.step k) * dist (U k) (U (k + 1)) ^ p
  -- `λ^{1-p} τs^{1-p} = 1/2`, i.e. `p λ^{1-p} c(τs) = 1/2`
  have hkey : lam ^ (1 - p) * τs ^ (1 - p) = 1 / 2 := by
    rw [← Real.mul_rpow hlam0.le hτs.le, hlam, div_mul_cancel₀ _ hτs.ne', ← Real.rpow_mul
      (by norm_num), show 1 / (p - 1) * (1 - p) = -1 by field_simp; ring, Real.rpow_neg_one]
    norm_num
  -- one step: `a_{k+1} - a_k ≤ (p-1) λ τ_k a_{k+1} + p λ^{1-p} c_k`
  have hstep : ∀ k, a (k + 1) - a k ≤
      (p - 1) * lam * P.step k * a (k + 1) + p * lam ^ (1 - p) * c k := by
    intro k
    set x := dist (U (k + 1)) us
    set y := dist (U k) us
    set d := dist (U k) (U (k + 1))
    have hτk := P.step_pos k
    have hxy : x - y ≤ d := by
      have := dist_triangle (U (k + 1)) (U k) us
      rw [dist_comm (U (k + 1)) (U k)] at this
      linarith
    have hinc : x ^ p - y ^ p ≤ p * x ^ (p - 1) * d := by
      rcases le_or_gt y x with hle | hlt
      · exact (rpow_sub_rpow_le dist_nonneg hle hp.le).trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      · have : x ^ p - y ^ p < 0 := sub_neg.2 (Real.rpow_lt_rpow dist_nonneg hlt hp0)
        exact this.le.trans (by positivity)
    have hy := young_step hp (dist_nonneg (x := U (k + 1)) (y := us))
      (dist_nonneg (x := U k) (y := U (k + 1))) (mul_pos hlam0 hτk)
    have hc : (lam * P.step k) ^ (1 - p) * d ^ p = p * lam ^ (1 - p) * c k := by
      simp only [c, coeffP, d]
      rw [Real.mul_rpow hlam0.le hτk.le]; field_simp
    simp only [a]
    rw [← hc]
    nlinarith [hy, hinc]
  -- summed
  have hsum : ∀ n, a n - a 0 ≤ (p - 1) * lam * ∑ k ∈ Finset.range n, P.step k * a (k + 1) +
      p * lam ^ (1 - p) * ∑ k ∈ Finset.range n, c k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have := hstep n
      nlinarith
  -- energy and lower bound
  have henergy := fun n => discrete_energy_sum hnb hp0 hU h0 n
  have hlow := fun n => sub_le_toReal_of_coercive hnb hτs hm (hU.mem_dom hnb h0 n)
  -- the implicit recursion
  set A := 2 * a 0 + p * τs ^ (p - 1) * ((φ (U 0)).toReal - m)
  have hpl : p * lam ^ (1 - p) * coeffP p τs = 1 / 2 := by
    simp only [coeffP]; rw [← hkey]; field_simp
  have hpl2 : 2 * (p * lam ^ (1 - p)) = p * τs ^ (p - 1) := by
    have h1 : lam ^ (1 - p) = 1 / 2 * τs ^ (p - 1) := by
      rw [show τs ^ (p - 1) = (τs ^ (1 - p))⁻¹ by
        rw [← Real.rpow_neg hτs.le]; ring_nf]
      field_simp
      linarith [hkey]
    rw [h1]; ring
  set K := p * lam ^ (1 - p) with hK
  have hK0 : 0 ≤ K := by positivity
  have hrec : ∀ n, a n ≤ A + α * ∑ k ∈ Finset.range n, P.step k * a (k + 1) := by
    intro n
    have h1 := hsum n
    have h2 := henergy n
    have h3 := hlow n
    rw [dist_comm] at h3
    have hE : ∑ k ∈ Finset.range n, c k ≤
        (φ (U 0)).toReal - m + coeffP p τs * a n := by simp only [c, a] at *; linarith
    have h4 := mul_le_mul_of_nonneg_left hE hK0
    have e1 : K * ((φ (U 0)).toReal - m + coeffP p τs * a n) =
        K * ((φ (U 0)).toReal - m) + a n / 2 := by
      rw [mul_add, ← mul_assoc K, hpl]; ring
    have e2 : 2 * (K * ((φ (U 0)).toReal - m)) = p * τs ^ (p - 1) * ((φ (U 0)).toReal - m) := by
      rw [← mul_assoc, hpl2]
    have e3 : α * ∑ k ∈ Finset.range n, P.step k * a (k + 1) =
        2 * ((p - 1) * lam * ∑ k ∈ Finset.range n, P.step k * a (k + 1)) := by
      rw [hαlam]; ring
    simp only [A]
    linarith
  have hA : 0 ≤ A := by
    have h3 := hlow 0
    rw [dist_comm] at h3
    have h4 := mul_le_mul_of_nonneg_left (show m - (φ (U 0)).toReal ≤ coeffP p τs * a 0 by
      simp only [a]; linarith) hK0
    have e1 : K * (coeffP p τs * a 0) = a 0 / 2 := by rw [← mul_assoc, hpl]; ring
    have e2 : 2 * (K * ((φ (U 0)).toReal - m)) = p * τs ^ (p - 1) * ((φ (U 0)).toReal - m) := by
      rw [← mul_assoc, hpl2]
    simp only [A]
    nlinarith [ha0 0]
  -- Gronwall with weights `w i = τ_{i}` shifted
  set w : ℕ → ℝ := fun i => if i = 0 then 0 else P.step (i - 1)
  have hshift : ∀ n, ∑ k ∈ Finset.range n, P.step k * a (k + 1) =
      ∑ j ∈ Finset.range (n + 1), w j * a j := by
    intro n
    rw [Finset.sum_range_succ']
    simp [w]
  have hG := discrete_gronwall_implicit (a := a) (τ := w) (A := A) (α := α) (m := 1 / 2) (n := n)
    hA hα0 (by norm_num) (fun i _ => ha0 i)
    (fun i _ => by simp only [w]; split_ifs <;> [exact le_rfl; exact (P.step_pos _).le])
    (fun i _ => by
      simp only [w]; split_ifs
      · simp
      · exact (mul_le_mul_of_nonneg_left (P.step_le_mesh _) hα0).trans hmesh)
    (fun i _ => by rw [← hshift]; exact hrec i)
  have hwsum : ∑ i ∈ Finset.range n, w i ≤ P.t n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ']
      simp only [w, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, add_zero]
      rw [P.t_succ]
      simp only [Partition.t]
      linarith [P.step_pos k]
  calc a n ≤ A / (1 - 1 / 2) * Real.exp (α / (1 - 1 / 2) * ∑ i ∈ Finset.range n, w i) := hG
    _ ≤ A / (1 - 1 / 2) * Real.exp (α / (1 - 1 / 2) * P.t n) := by
        gcongr
    _ = 2 * A * Real.exp (2 * α * P.t n) := by ring_nf

/-- **AGS (3.2.6), energy part**: `∑_{k<n} c(τ_{k+1}) d(U^k,U^{k+1})^p ≤ φ(U^0) - φ(U^n)
≤ φ(U^0) - m + c(τs) d(U^n, u*)^p`. -/
theorem discrete_energy_le {φ : X → EReal} (hnb : NeverBot φ) {p τs m : ℝ} (hp : 0 < p)
    (hτs : 0 < τs) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) {P : Partition}
    {U : ℕ → X} (hU : IsDiscreteSolution φ p P U) (h0 : U 0 ∈ dom φ) (n : ℕ) :
    ∑ k ∈ Finset.range n, coeffP p (P.step k) * dist (U k) (U (k + 1)) ^ p ≤
        (φ (U 0)).toReal - (φ (U n)).toReal ∧
      (φ (U 0)).toReal - (φ (U n)).toReal ≤
        (φ (U 0)).toReal - m + coeffP p τs * dist (U n) us ^ p := by
  have h1 := discrete_energy_sum hnb hp hU h0 n
  have h2 := sub_le_toReal_of_coercive hnb hτs hm (hU.mem_dom hnb h0 n)
  rw [dist_comm] at h2
  constructor <;> linarith

/-- `(a + b)^p ≤ 2^{p-1}(a^p + b^p)` for `a, b ≥ 0`, `p ≥ 1`. -/
theorem add_rpow_le_two {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := add_rpow_le ha hb hp (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) ^ (1 - p) = 2 ^ (p - 1) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, e] at h
  linarith

/-- **AGS (3.2.7)**, corrected power (`(3.2.19)` claims `|τ|` for every `p`; the right power is
`|τ|^{p-1}`): for `t ∈ (t_{n-1}, t_n]`, if `d(U^k, u*)^p ≤ M` for `k ≤ n` and
`2^p c(τs) ≤ c(|τ|)` (a smallness condition on the mesh), then
`d(Ũ(t), U^n)^p ≤ 3·2^{p-1} p |τ|^{p-1} (φ(U^0) - m + 2^{p-1} c(τs) M)`. -/
theorem dist_deGiorgiInterp_rpow_le {φ : X → EReal} (hnb : NeverBot φ) {p τs m : ℝ}
    (hp : 1 < p) (hτs : 0 < τs) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us)
    {P : Partition} (hmesh : 2 ^ p * coeffP p τs ≤ coeffP p P.mesh) {U : ℕ → X}
    (hU : IsDiscreteSolution φ p P U) (h0 : U 0 ∈ dom φ) {V : ℝ → X}
    (hV : IsDeGiorgiInterp φ p P U V) {M : ℝ} {n : ℕ}
    (hM : ∀ k ≤ n + 1, dist (U k) us ^ p ≤ M) {t : ℝ} (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) :
    dist (V t) (U (n + 1)) ^ p ≤
      3 * 2 ^ (p - 1) * p * P.mesh ^ (p - 1) *
        ((φ (U 0)).toReal - m + 2 ^ (p - 1) * coeffP p τs * M) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hD : (dom φ).Nonempty := ⟨U 0, h0⟩
  set δ := t - P.t n
  have hδ : 0 < δ := sub_pos.2 ht.1
  have hδτ : δ ≤ P.step n := by have := ht.2; rw [P.t_succ] at this; simp only [δ]; linarith
  have hδm : δ ≤ P.mesh := hδτ.trans (P.step_le_mesh n)
  have hidx : P.index t = n + 1 := P.index_of_mem_Ioc ht
  have hVt : V t ∈ resolvent φ p δ (U n) := by
    have := hV t (lt_of_le_of_lt (P.t_nonneg n) ht.1); rwa [hidx, Nat.add_sub_cancel] at this
  have hVD := mem_dom_of_mem_resolvent hnb hD hVt
  have hUn := hU.mem_dom hnb h0 n
  have hUn1 := hU.mem_dom hnb h0 (n + 1)
  set cs := coeffP p τs
  have hcs : 0 ≤ cs := div_nonneg (Real.rpow_nonneg hτs.le _) hp0.le
  set two := (2 : ℝ) ^ (p - 1)
  have htwo : 1 ≤ two := Real.one_le_rpow (by norm_num) hp1.le
  have htwop : (2 : ℝ) ^ p = 2 * two := by
    have e : (2 : ℝ) ^ p = 2 ^ ((p - 1) + 1) := by congr 1; ring
    rw [e, Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  -- energies
  obtain ⟨e1, -⟩ := discrete_energy_le hnb hp0 hτs hm hU h0 n
  have hφn : (φ (U n)).toReal ≤ (φ (U 0)).toReal := by
    have := Finset.sum_nonneg (s := Finset.range n) (f := fun k =>
      coeffP p (P.step k) * dist (U k) (U (k + 1)) ^ p) fun k _ =>
        mul_nonneg (div_nonneg (Real.rpow_nonneg (P.step_pos k).le _) hp0.le)
          (Real.rpow_nonneg dist_nonneg _)
    linarith
  have hlowV := sub_le_toReal_of_coercive hnb hτs hm hVD
  have hlowUn1 := sub_le_toReal_of_coercive hnb hτs hm hUn1
  rw [dist_comm] at hlowUn1
  -- the bound for `D = d(U^n, Ũ(t))^p`
  set D := dist (U n) (V t) ^ p
  have hD0 : 0 ≤ D := Real.rpow_nonneg dist_nonneg _
  have hmin := toReal_add_le_of_mem_resolvent hnb hδ hVt hVD hUn
  rw [dist_self, Real.zero_rpow hp0.ne', mul_zero, add_zero] at hmin
  have htri : dist us (V t) ^ p ≤ two * (dist (U n) us ^ p + D) := by
    calc dist us (V t) ^ p ≤ (dist (U n) us + dist (U n) (V t)) ^ p := by
          gcongr
          calc dist us (V t) ≤ dist us (U n) + dist (U n) (V t) := dist_triangle _ _ _
            _ = _ := by rw [dist_comm us]
      _ ≤ _ := add_rpow_le_two dist_nonneg dist_nonneg hp.le
  have hcδ : 2 * two * cs ≤ coeffP p δ := by
    rw [← htwop]
    exact hmesh.trans ((coeffP_strictAntiOn hp).antitoneOn hδ (P.mesh_pos) hδm)
  have hcδpos : 0 < coeffP p δ := div_pos (Real.rpow_pos_of_pos hδ _) hp0
  have hMn : dist (U n) us ^ p ≤ M := hM n (by omega)
  have hMn1 : dist (U (n + 1)) us ^ p ≤ M := hM (n + 1) le_rfl
  set K := (φ (U 0)).toReal - m + two * cs * M
  have hK : 0 ≤ K := by
    have h0' := sub_le_toReal_of_coercive hnb hτs hm h0
    have := hM 0 (by omega)
    rw [dist_comm] at h0'
    have hM0 : 0 ≤ M := (Real.rpow_nonneg dist_nonneg _).trans this
    have : cs * dist (U 0) us ^ p ≤ two * cs * M := by
      have h1 := mul_le_mul_of_nonneg_left this hcs
      nlinarith [mul_nonneg (sub_nonneg.2 htwo) (mul_nonneg hcs hM0)]
    simp only [K]; linarith
  -- `c(δ) D ≤ 2K`, hence `D ≤ 2 p δ^{p-1} K`
  have hcD : coeffP p δ * D ≤ 2 * K := by
    have h1 : coeffP p δ * D ≤ (φ (U n)).toReal - (φ (V t)).toReal := by
      simp only [coeffP, D] at hmin ⊢; linarith
    have h2 : (φ (U n)).toReal - (φ (V t)).toReal ≤
        (φ (U 0)).toReal - m + cs * (two * (M + D)) := by
      have := mul_le_mul_of_nonneg_left htri hcs
      have h3 : cs * (two * (dist (U n) us ^ p + D)) ≤ cs * (two * (M + D)) := by gcongr
      linarith
    have h4 : two * cs * D ≤ coeffP p δ * D / 2 := by
      have := mul_le_mul_of_nonneg_right hcδ hD0; linarith
    have e : cs * (two * (M + D)) = two * cs * M + two * cs * D := by ring
    have : coeffP p δ * D ≤ (φ (U 0)).toReal - m + two * cs * M + coeffP p δ * D / 2 := by
      linarith
    simp only [K]; linarith
  have hcinv : 1 / coeffP p δ = p * δ ^ (p - 1) := by
    simp only [coeffP]; rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hδ.le]; field_simp
  have hDle : D ≤ 2 * p * P.mesh ^ (p - 1) * K := by
    have : D ≤ 2 * K * (1 / coeffP p δ) := by
      rw [mul_one_div, le_div_iff₀ hcδpos]; linarith
    rw [hcinv] at this
    have hδp : δ ^ (p - 1) ≤ P.mesh ^ (p - 1) := Real.rpow_le_rpow hδ.le hδm hp1.le
    calc D ≤ 2 * K * (p * δ ^ (p - 1)) := this
      _ ≤ 2 * K * (p * P.mesh ^ (p - 1)) := by gcongr
      _ = 2 * p * P.mesh ^ (p - 1) * K := by ring
  -- the step `d(U^n, U^{n+1})^p ≤ p |τ|^{p-1} K`
  have hstep : dist (U n) (U (n + 1)) ^ p ≤ p * P.mesh ^ (p - 1) * K := by
    have hmin2 := toReal_add_le_of_mem_resolvent hnb (P.step_pos n) (hU n) hUn1 hUn
    rw [dist_self, Real.zero_rpow hp0.ne', mul_zero, add_zero] at hmin2
    have hcτ : 1 / coeffP p (P.step n) = p * P.step n ^ (p - 1) := by
      simp only [coeffP]
      rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg (P.step_pos n).le]; field_simp
    have hc0 : 0 < coeffP p (P.step n) := div_pos (Real.rpow_pos_of_pos (P.step_pos n) _) hp0
    have hE : coeffP p (P.step n) * dist (U n) (U (n + 1)) ^ p ≤ K := by
      have hM0 : 0 ≤ M := (Real.rpow_nonneg dist_nonneg _).trans hMn1
      have : cs * dist (U (n + 1)) us ^ p ≤ two * cs * M := by
        have := mul_le_mul_of_nonneg_left hMn1 hcs
        nlinarith [mul_nonneg (sub_nonneg.2 htwo) (mul_nonneg hcs hM0)]
      simp only [coeffP] at hmin2 ⊢; simp only [K]; linarith
    have h1 : dist (U n) (U (n + 1)) ^ p ≤ K * (1 / coeffP p (P.step n)) := by
      rw [mul_one_div, le_div_iff₀ hc0]; linarith
    rw [hcτ] at h1
    have hτp : P.step n ^ (p - 1) ≤ P.mesh ^ (p - 1) :=
      Real.rpow_le_rpow (P.step_pos n).le (P.step_le_mesh n) hp1.le
    calc dist (U n) (U (n + 1)) ^ p ≤ K * (p * P.step n ^ (p - 1)) := h1
      _ ≤ K * (p * P.mesh ^ (p - 1)) := by gcongr
      _ = p * P.mesh ^ (p - 1) * K := by ring
  -- combine
  have hfin : dist (V t) (U (n + 1)) ^ p ≤ two * (D + dist (U n) (U (n + 1)) ^ p) := by
    calc dist (V t) (U (n + 1)) ^ p ≤ (dist (U n) (V t) + dist (U n) (U (n + 1))) ^ p := by
          gcongr
          calc dist (V t) (U (n + 1)) ≤ dist (V t) (U n) + dist (U n) (U (n + 1)) :=
                dist_triangle _ _ _
            _ = _ := by rw [dist_comm (V t)]
      _ ≤ _ := add_rpow_le_two dist_nonneg dist_nonneg hp.le
  have hmp : 0 ≤ p * P.mesh ^ (p - 1) * K := by
    have := P.mesh_pos; positivity
  calc dist (V t) (U (n + 1)) ^ p ≤ two * (D + dist (U n) (U (n + 1)) ^ p) := hfin
    _ ≤ two * (2 * p * P.mesh ^ (p - 1) * K + p * P.mesh ^ (p - 1) * K) := by gcongr
    _ = 3 * two * p * P.mesh ^ (p - 1) * K := by ring

end GradientFlows
