/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Sec4.EndpointSlopes
import EVIPaper.Sec3.ReactionObstruction

/-! Boundary cases for the endpoint slopes of Theorem 4.3. Author: codex. -/

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 Filter Set
open scoped Topology

namespace EndpointSlopeChecks

/-- An infinite upper endpoint occurs for a superlinear density. -/
theorem superlinear {p : ℝ} (hp : 1 < p) :
    Tendsto (fun s : ℝ ↦ (G1of2 (fun c : ℝ ↦ c ^ p) (fun c ↦ p * c ^ (p - 1)) s : EReal))
      atTop (𝓝 ⊤) := by
  simpa only [(rpow_endpoint_slopes hp).2] using ex_d2_recession_limit (isEnergyDensity_rpow hp)
    (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl hs.ne'))

/-- A derivative with extended infimum minus infinity rules out every real LMS rate. -/
theorem no_rate_at_bot {E E₁ E₂ : ℝ → ℝ} (hE : IsEnergyDensity E)
    (h₁ : ∀ s, 0 < s → HasDerivAt E (E₁ s) s) (h₂ : ∀ s, 0 < s → HasDerivAt E₁ (E₂ s) s)
    (hlo : (⨅ s : Ioi (0 : ℝ), (G1of2 E E₁ s : EReal)) = ⊥) (lam : ℝ) :
    ¬ LMSCondition 2 lam E := by
  intro h
  have hle := ((ex_d2_lms_iff_inf hE h₁ h₂).mp h).2
  rw [hlo] at hle
  exact (EReal.bot_lt_coe _).not_ge hle

private noncomputable abbrev rootDensity (c : ℝ) := -(c ^ (1 / 2 : ℝ))
private noncomputable abbrev rootDeriv (c : ℝ) := -((1 / 2 : ℝ) * c ^ ((1 / 2 : ℝ) - 1))

private theorem root_aux {s : ℝ} (hs : 0 < s) : Gof2 rootDensity s = -1 := by
  change -((s ^ 2) ^ (1 / 2 : ℝ)) / s = -1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le, div_eq_iff hs.ne']
  ring

/-- The nonzero intercept of the square-root example is allowed at the open endpoint. -/
theorem square_root :
    let S := G1of2 rootDensity rootDeriv '' Ioi (0 : ℝ)
    2 * (sInf S - sSup S) = 0 := by
  have hLip : LipschitzOnWith 0 (Gof2 rootDensity) (Ioi 0) := by
    intro x hx y hy
    rw [root_aux hx, root_aux hy]
    simp
  apply (ex_d2_zero_iff_sqrt_density
    (isEnergyDensity_neg_rpow (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num))
    (fun s hs ↦ (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs.ne')).neg) hLip).mpr
  exact ⟨1, 0, zero_le_one, fun c _ ↦ by simp [Real.sqrt_eq_rpow]⟩

/-- For the quadratic density the domain condition is automatic but the derivative
is unbounded above. The two-space measure theorem still needs the Lipschitz hypothesis. -/
theorem quadratic_domain_guard :
    let E := fun c : ℝ ↦ c ^ 2
    ConvexOn ℝ (Ioi 0) (Gof2 E) ∧ Tendsto (Gof2 E) (𝓝[>] 0) (𝓝 0) ∧
      (∀ s : ℝ, HasDerivAt (Gof2 E) (3 * s ^ 2) s) ∧
      Tendsto (fun s : ℝ ↦ 3 * s ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      slopeZero E = 0 ∧ slopeInf E = ⊤ ∧
      ¬ ∃ K : NNReal, LipschitzOnWith K (Gof2 E) (Ioi 0) := by
  intro E
  have hG : Gof2 E = (fun s : ℝ ↦ s ^ 3) := by
    funext s
    change (s ^ 2) ^ 2 / s = s ^ 3
    by_cases h : s = 0
    · simp [h]
    · field_simp
  rw [hG]
  have hslopes : slopeZero E = 0 ∧ slopeInf E = ⊤ := by
    simpa only [E, Real.rpow_two] using rpow_endpoint_slopes (by norm_num : (1 : ℝ) < 2)
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * s ^ 2) s := by
    simpa using hasDerivAt_pow 3 s
  have hlim (f : ℝ → ℝ) (hc : Continuous f) (hz : f 0 = 0) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [hz] using ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  refine ⟨(convexOn_pow 3).subset Ioi_subset_Ici_self (convex_Ioi _),
    hlim _ (by fun_prop) (by norm_num), hd, hlim _ (by fun_prop) (by norm_num),
    hslopes.1, hslopes.2, ?_⟩
  rintro ⟨K, hLip⟩
  have hpos : 0 < (K : ℝ) + 1 := by positivity
  have hb := (hd ((K : ℝ) + 1)).le_of_lipschitzOn (Ioi_mem_nhds hpos) hLip
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
  nlinarith [K.coe_nonneg, sq_nonneg (K : ℝ)]

end EndpointSlopeChecks
