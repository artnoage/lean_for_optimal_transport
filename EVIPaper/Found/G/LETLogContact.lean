module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.HopfLaxKernel
public import EVIPaper.Found.G.LETLogTransforms
import Mathlib.Tactic

/-! codex. Finite and closed logarithmic contact sets for the Hellinger–Kantorovich
cost in LMS23, Theorem 3.2(3), equation (3.13). The proof uses semicontinuity and the short-pair
inequality, including at pairs of infinite potential values. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open Set Filter
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- Equality in the logarithmic cost between two finite values at strictly short distance. -/
def logFiniteContact (τ : ℝ) (f g : X → EReal) : Set (X × X) :=
  {z | dist z.1 z.2 < Real.pi / 2 ∧ ∃ a b : ℝ, f z.1 = (a : EReal) ∧ g z.2 = (b : EReal) ∧
    b - a = -Real.log (Real.cos (dist z.1 z.2)) / τ}

/-- Finite contact together with distant pairs at a vanishing marginal factor. -/
def logContactSet (τ : ℝ) (f g : X → EReal) : Set (X × X) :=
  logFiniteContact τ f g ∪ {z | Real.pi / 2 ≤ dist z.1 z.2 ∧ (f z.1 = ⊥ ∨ g z.2 = ⊤)}

/-- The finite contacts form the relatively open, strictly short portion of the extended set. -/
theorem logFiniteContact_eq_logContactSet_inter (τ : ℝ) (f g : X → EReal) :
    logFiniteContact τ f g = logContactSet τ f g ∩ {z | dist z.1 z.2 < Real.pi / 2} := by
  ext z
  refine ⟨fun h ↦ ⟨Or.inl h, h.1⟩, ?_⟩
  rintro ⟨h | h, hd⟩
  · exact h
  · exact (hd.not_ge h.1).elim

theorem exp_eq_hopfLaxCos_of_log_contact {a b d τ : ℝ} (hτ : 0 < τ) (hd₀ : 0 ≤ d)
    (hd : d < Real.pi / 2) (hc : b - a = -Real.log (Real.cos d) / τ) :
    Real.exp (τ * (a - b)) = hopfLaxCos d := by
  have hcos : 0 < Real.cos d :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩
  have he := (eq_div_iff hτ.ne').mp hc
  rw [show τ * (a - b) = Real.log (Real.cos d) by nlinarith only [he],
    Real.exp_log hcos, hopfLaxCos, min_eq_left hd.le]

variable {τ : ℝ} {f g : X → EReal} {z : X × X}

private theorem exp_le_cos_of_mem_closure_strict (hτ : 0 < τ) (hf : LowerSemicontinuous f)
    (hg : UpperSemicontinuous g) (hz : z ∈ closure (logContactSet τ f g)) {a b : ℝ}
    (ha : (a : EReal) < f z.1) (hb : g z.2 < (b : EReal)) :
    Real.exp (τ * (a - b)) ≤ hopfLaxCos (dist z.1 z.2) := by
  let C : Set (X × X) := {p | f p.1 ≤ (a : EReal)} ∪
    ({p | (b : EReal) ≤ g p.2} ∪ {p | Real.exp (τ * (a - b)) ≤ hopfLaxCos (dist p.1 p.2)})
  have hC : IsClosed C := ((hf.isClosed_preimage (a : EReal)).preimage continuous_fst).union
    (((hg.isClosed_preimage (b : EReal)).preimage continuous_snd).union
      (isClosed_le continuous_const (Real.continuous_cos.comp
        ((continuous_fst.dist continuous_snd).min continuous_const))))
  have hsub : logContactSet τ f g ⊆ C := by
    intro p hp
    rcases hp with ⟨hd, u, v, hu, hv, he⟩ | ⟨_, hbot | htop⟩
    · by_cases hlu : f p.1 ≤ (a : EReal)
      · exact Or.inl hlu
      by_cases hrv : (b : EReal) ≤ g p.2
      · exact Or.inr (Or.inl hrv)
      rw [hu] at hlu
      rw [hv] at hrv
      have hau : a < u := EReal.coe_lt_coe_iff.mp (lt_of_not_ge hlu)
      have hvb : v < b := EReal.coe_lt_coe_iff.mp (lt_of_not_ge hrv)
      exact Or.inr (Or.inr ((Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith : a - b ≤ u - v) hτ.le)).trans_eq
          (exp_eq_hopfLaxCos_of_log_contact hτ dist_nonneg hd he)))
    · exact Or.inl (show f p.1 ≤ (a : EReal) by rw [hbot]; exact bot_le)
    · exact Or.inr (Or.inl (show (b : EReal) ≤ g p.2 by rw [htop]; exact le_top))
  rcases closure_minimal hsub hC hz with h | h | h
  · exact (ha.not_ge h).elim
  · exact (hb.not_ge h).elim
  · exact h

private theorem exp_le_cos_of_mem_closure (hτ : 0 < τ) (hf : LowerSemicontinuous f)
    (hg : UpperSemicontinuous g) (hz : z ∈ closure (logContactSet τ f g)) {a b : ℝ}
    (ha : (a : EReal) ≤ f z.1) (hb : g z.2 ≤ (b : EReal)) :
    Real.exp (τ * (a - b)) ≤ hopfLaxCos (dist z.1 z.2) := by
  have hcont : Continuous (fun e : ℝ ↦ Real.exp (τ * ((a - e) - (b + e)))) := by fun_prop
  have htend := hcont.continuousAt (x := 0) |>.tendsto |>.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply le_of_tendsto (by simpa only [sub_zero, add_zero] using htend)
  filter_upwards [self_mem_nhdsWithin] with e he
  exact exp_le_cos_of_mem_closure_strict hτ hf hg hz
    ((EReal.coe_lt_coe_iff.mpr (sub_lt_self a he)).trans_le ha)
    (hb.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right b he)))

private theorem pole_exclusion_at_short_closure
    (hadm : ∀ x y, dist x y < Real.pi / 2 →
      g y ≤ f x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal))
    (hz : z ∈ closure (logContactSet τ f g)) (hd : dist z.1 z.2 < Real.pi / 2) :
    f z.1 ≠ ⊥ ∧ g z.2 ≠ ⊤ := by
  have hN : ∀ᶠ p : X × X in 𝓝 z, dist p.1 p.2 < Real.pi / 2 :=
    (continuous_fst.dist continuous_snd).continuousAt.tendsto (Iio_mem_nhds hd)
  have hL : ∀ᶠ p : X × X in 𝓝 z, dist z.1 p.2 < Real.pi / 2 :=
    (continuous_const.dist continuous_snd).continuousAt.tendsto (Iio_mem_nhds hd)
  have hR : ∀ᶠ p : X × X in 𝓝 z, dist p.1 z.2 < Real.pi / 2 :=
    (continuous_fst.dist continuous_const).continuousAt.tendsto (Iio_mem_nhds hd)
  obtain ⟨p, hp, hpN, hpL, hpR⟩ :=
    ((mem_closure_iff_frequently.mp hz).and_eventually (hN.and (hL.and hR))).exists
  obtain ⟨_, u, v, hu, hv, _⟩ : p ∈ logFiniteContact τ f g := by
    rcases hp with hp | hp
    · exact hp
    · exact (hpN.not_ge hp.1).elim
  constructor
  · intro hbot
    have h := hadm z.1 p.2 hpL
    rw [hbot, hv, EReal.bot_add] at h
    exact EReal.coe_ne_bot v (le_bot_iff.mp h)
  · intro htop
    have h := hadm p.1 z.2 hpR
    rw [htop, hu, ← EReal.coe_add] at h
    exact EReal.coe_ne_top _ (top_le_iff.mp h)

/-- For semicontinuous admissible potentials, limits of finite contacts may add only the
distant source-bottom or target-top pairs. This includes one-sided tightened pairs. -/
theorem isClosed_logContactSet_of_admissible (hτ : 0 < τ) (hf : LowerSemicontinuous f)
    (hg : UpperSemicontinuous g) (hadm : ∀ x y, dist x y < Real.pi / 2 →
      g y ≤ f x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal)) :
    IsClosed (logContactSet τ f g) := by
  apply isClosed_of_closure_subset
  intro z hz
  by_cases hfb : f z.1 = ⊥
  · right
    exact ⟨le_of_not_gt fun hd ↦ (pole_exclusion_at_short_closure hadm hz hd).1 hfb, Or.inl hfb⟩
  by_cases hgt : g z.2 = ⊤
  · right
    exact ⟨le_of_not_gt fun hd ↦ (pole_exclusion_at_short_closure hadm hz hd).2 hgt, Or.inr hgt⟩
  obtain ⟨a, _, ha⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr hfb)
  obtain ⟨b, hb, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hgt)
  have hbound := fun {a b : ℝ} (ha : (a : EReal) ≤ f z.1) (hb : g z.2 ≤ (b : EReal)) ↦
    exp_le_cos_of_mem_closure hτ hf hg hz ha hb
  have hd : dist z.1 z.2 < Real.pi / 2 := by
    by_contra! hfar
    have h := hbound ha.le hb.le
    rw [hopfLaxCos_of_far hfar] at h
    exact (Real.exp_pos _).not_ge h
  have hft : f z.1 ≠ ⊤ := by
    intro ht
    have h := (hbound (a := b + 1) (ht ▸ le_top) hb.le).trans (hopfLaxCos_le_one _)
    have := Real.exp_le_one_iff.mp h
    linarith
  have hgb : g z.2 ≠ ⊥ := by
    intro hbot
    have h := (hbound (b := a - 1) ha.le (hbot ▸ bot_le)).trans (hopfLaxCos_le_one _)
    have := Real.exp_le_one_iff.mp h
    linarith
  let F := (f z.1).toReal
  let G := (g z.2).toReal
  have hF : f z.1 = (F : EReal) := (EReal.coe_toReal hft hfb).symm
  have hG : g z.2 = (G : EReal) := (EReal.coe_toReal hgt hgb).symm
  have hcap := hbound hF.ge hG.le
  rw [hopfLaxCos, min_eq_left hd.le] at hcap
  have hlog : τ * (F - G) ≤ Real.log (Real.cos (dist z.1 z.2)) := by
    rw [← Real.log_exp (τ * (F - G))]
    exact Real.log_le_log (Real.exp_pos _) hcap
  have had := hadm z.1 z.2 hd
  rw [hF, hG, ← EReal.coe_add, EReal.coe_le_coe_iff] at had
  refine Or.inl ⟨hd, F, G, hF, hG, (eq_div_iff hτ.ne').mpr ?_⟩
  have hlo := (le_div_iff₀ hτ).mp (show G - F ≤ -Real.log (Real.cos (dist z.1 z.2)) / τ by linarith)
  nlinarith only [hlo, hlog]

/-- The one-sided tightening from LMS23 Theorem 3.2(3) has closed extended contact. -/
theorem isClosed_logContactSet_logBackward (hτ : 0 < τ) (hg : UpperSemicontinuous g) :
    IsClosed (logContactSet τ (logBackward τ g) g) :=
  isClosed_logContactSet_of_admissible hτ (lowerSemicontinuous_logBackward τ g) hg
    (logBackward_admissible τ g)

end EVIPaper.LogEntropyTransport
