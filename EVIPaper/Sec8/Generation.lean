module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Energy
public import EVIPaper.Sec2.MS.Flow
public import EVIPaper.Sec2.MS.Convex
public import EVIPaper.Sec5.Scheme
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec6.EVILimits
public import EVIPaper.Sec8.Sublevel

/-!
# Section 8.2: the abstract generation theorem under sublevel semiconvexity

Paper: `sec-sublevel.tex`, Section `sub:ss-abstract`: hypotheses (A1)–(A3) (`sub:A1`–`sub:A3`),
Theorem `sub:abstract`, the constant `sub:eq-Lambda`.

The hypotheses (A1)–(A3) are the structure `AbstractHyp φ A κ` of Section 5 (it contains no
convexity hypothesis). Its A1 is precisely the a.e. derivative estimate `DerivGeomHyp`,
not the stronger LAC and semiconcavity package `GeomHyp`. Absolute continuity of squared
distance along geodesics yields the secant estimate by `DerivGeomHyp.deriv_secant`.
The space is a complete geodesic metric space
(`[CompleteSpace X] [GeodesicSpace X]`).

## The three steps of the proof

* **Regular data** (`regular_data`).  For `x₀ ∈ ⋃ A j` and a level `c ≥ φ(x₀)` the Section 5
  construction is run with `ℓ = -λ_{c̄}`, `c̄ = g(c+1)`, and with the convexity set
  `K = 𝒳_{c̄}`: this is Sec5 `cp_abstract_step12_on`, the form of Steps 1–2 of Theorem
  `cp:abstract` in which weak `(-ℓ)`-convexity is asked only between the points of a set `K`
  that contains the sublevel of the initial point, the admissible interpolants and the
  observers (`IsConvexitySet`).  (SL) and the geodesic property give exactly this for
  `K = 𝒳_{c̄}` (`SL.isConvexitySet`).  The result is a curve satisfying `sub:eq-base` on `𝒳_c`
  with the constant `Λ(c) = 2λ_{g(c+1)} - 2` (`Lam`), to which all geodesic interpolants of the
  scheme converge.
* **Finite-energy data** (`finite_energy_data`).  For `x ∈ dom φ` and `C > φ(x)`, the
  solutions from a recovery sequence are `EVI_{Λ(C)}` solutions of the functional restricted
  to `𝒳_C`; the stability theorem of Section 2 (`exists_limit_solution`,
  \cite[Thm. 3.5]{MuS20}) gives the limit.
* **Restoring the constant** (`restore_constant`).  A curve satisfying `sub:eq-base` on a
  level `C ≥ g(c)` with any constant satisfies it on `𝒳_c` with the constant `λ_c`, if it
  starts in `𝒳_c`.  This is Sec2 `ms_cor_3_12_observer` (\cite[Cor. 3.12, Lemma 3.13]{MuS20}
  with the convexity hypothesis along the geodesics from the curve to the observer only),
  applied to the functional restricted to `𝒳_C`.

`sub_abstract` assembles the theorem; uniqueness and the semigroup property come from the
contraction estimate of Lemma `sub:restrict`.

The companion theorem `Sec8.sub_abstract_regularity` applies to clause (i) and supplies
the local Lipschitz and square-integrable speed assertions in (iii) (codex).
-/

@[expose] public section

namespace EVIPaper.Sec8

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.Sec6

variable {X : Type*} [MetricSpace X]

/-! ### (SL) supplies the admissibility needed by Section 5 -/

/-- Under (SL), in a geodesic space, `φ` is weakly `λ_c`-convex between the points of `𝒳_c`
(Sec5 `WeaklyConvexOn`). -/
theorem SL.weaklyConvexOn [GeodesicSpace X] {φ : X → EReal} {lamc g : ℝ → ℝ}
    (h : SL φ lamc g) (c : ℝ) : WeaklyConvexOn φ (lamc c) (sublevel φ c) := fun x hx y hy => by
  obtain ⟨γ, hγ⟩ := GeodesicSpace.exists_geodesic x y
  exact ⟨γ, hγ, h.convex c γ hγ.1 (by rw [hγ.2.1]; exact hx) (by rw [hγ.2.2]; exact hy)⟩

/-- **Under (SL), a sublevel is a convexity set for the Section 5 machinery.**  Let
`φ(x₀) ≤ c` and `g(c) ≤ c̄`.  Then `K = 𝒳_{c̄}` with `ℓ = -λ_{c̄}` is a convexity set for `x₀`
in the sense of Sec5 `IsConvexitySet`: it contains `𝒳_{φ(x₀)}`; any two of its points are
joined by a geodesic (the space is geodesic) along which `φ` is `λ_{c̄}`-convex; and every
geodesic between two points of `𝒳_{φ(x₀)} ⊆ 𝒳_c` stays in `𝒳_{g(c)} ⊆ 𝒳_{c̄}`. -/
theorem SL.isConvexitySet [GeodesicSpace X] {φ : X → EReal} {lamc g : ℝ → ℝ}
    (h : SL φ lamc g) {c cbar : ℝ} (hcb : g c ≤ cbar) {x₀ : X} (hx₀ : φ x₀ ≤ (c : EReal)) :
    IsConvexitySet φ (-lamc cbar) (sublevel φ cbar) x₀ := by
  have hccb : c ≤ cbar := (h.le_g c).trans hcb
  refine ⟨sublevel_subset_dom φ cbar, fun y hy => ?_, ?_, fun γ hγ h0 h1 _ θ hθ => ?_⟩
  · exact (hy.trans hx₀).trans (EReal.coe_le_coe_iff.2 hccb)
  · rw [neg_neg]
    exact h.weaklyConvexOn cbar
  · exact sublevel_mono φ hcb (h.energy_le c γ hγ (h0.trans hx₀) (h1.trans hx₀) θ hθ)

/-- **`sub:eq-Lambda`**: the construction constant `Λ(c) = 2 λ_{g(c+1)} - 2`. -/
def Lam (lamc g : ℝ → ℝ) (c : ℝ) : ℝ := 2 * lamc (g (c + 1)) - 2

/-- `Λ(c) ≤ λ_c`. -/
theorem Lam_le {φ : X → EReal} {lamc g : ℝ → ℝ} (h : SL φ lamc g) (c : ℝ) :
    Lam lamc g c ≤ lamc c := by
  unfold Lam
  have h1 : lamc (g (c + 1)) ≤ lamc c :=
    h.lam_antitone ((le_add_of_nonneg_right zero_le_one).trans (h.le_g (c + 1)))
  have h2 := h.lam_nonpos (g (c + 1))
  linarith

/-- `c ↦ Λ(c)` is non-increasing. -/
theorem Lam_antitone {φ : X → EReal} {lamc g : ℝ → ℝ} (h : SL φ lamc g) :
    Antitone (Lam lamc g) := fun a b hab => by
  unfold Lam
  have h1 : lamc (g (b + 1)) ≤ lamc (g (a + 1)) :=
    h.lam_antitone (h.g_mono (by linarith))
  linarith

section Generation

variable [CompleteSpace X] [GeodesicSpace X] {φ : X → EReal} {lamc g : ℝ → ℝ} {A : ℕ → Set X}
  {κ : ℕ → ℝ}

/-! ### Regular data -/

/-- **Proof of Theorem `sub:abstract`, regular data.**  For `x₀ ∈ ⋃ A j` and a level
`c ≥ φ(x₀)` there is a continuous curve `u` with `u 0 = x₀` that satisfies `sub:eq-base` on
`𝒳_c` with the constant `Λ(c)`, and to which all geodesic interpolants of all exact schemes
started at `x₀` converge uniformly on bounded time intervals, with the rate `√τ`. -/
theorem regular_data (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g)
    (hH : AbstractHyp φ A κ) {x₀ : X} (hx₀ : x₀ ∈ ⋃ j, A j) {c : ℝ}
    (hc : φ x₀ ≤ (c : EReal)) :
    ∃ u : ℝ → X, u 0 = x₀ ∧ IsBaseSolution φ c (Lam lamc g c) u ∧
      ∀ T : ℝ, 0 < T → ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∀ U : ℕ → X,
        U 0 = x₀ → IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U → ∀ w : ℝ → X,
          IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w → ∀ t ∈ Icc (0 : ℝ) T,
            dist (w t) (u t) ≤ C * Real.sqrt τ := by
  have hℓ : 0 ≤ -lamc (g (c + 1)) := neg_nonneg.2 (hSL.lam_nonpos _)
  have hK := hSL.isConvexitySet (c := c) (cbar := g (c + 1)) (hSL.g_mono (by linarith)) hc
  obtain ⟨u, hu0, hcont, hen, -, hevi, hconv⟩ := cp_abstract_step12_on hbot hlsc hℓ hH hx₀ hK
  have e : -2 * (-lamc (g (c + 1)) + 1) = Lam lamc g c := by
    unfold Lam
    ring
  refine ⟨u, hu0, ⟨hcont.continuousOn, fun t _ => (hen t).trans hc,
    fun v hv s t hs hst => ?_⟩, hconv⟩
  rw [← e]
  refine hevi v (sublevel_subset_dom φ c hv) ?_ s t hs hst.le
  -- the recovery sequence of (A3) eventually has energy at most `c + 1 ≤ g(c+1)`
  obtain ⟨xs, hxs, hlim, hφ⟩ := hH.A3 v (sublevel_subset_dom φ c hv)
  have hev : ∀ᶠ m in atTop, φ (xs m) < (((c + 1 : ℝ)) : EReal) :=
    (tendsto_order.1 hφ).2 _ (lt_of_le_of_lt hv (EReal.coe_lt_coe_iff.2 (by linarith)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨fun m => xs (m + N), fun m => ⟨hxs (m + N), ?_⟩,
    (tendsto_add_atTop_iff_nat N).2 hlim, (tendsto_add_atTop_iff_nat N).2 hφ⟩
  exact (le_of_lt (hN (m + N) (Nat.le_add_left _ _))).trans
    (EReal.coe_le_coe_iff.2 (hSL.le_g (c + 1)))

omit [CompleteSpace X] in
/-- Existence of the schemes: for a regular `x₀` and `T > 0`, exact schemes up to the index
`⌈T/τ⌉` and geodesic interpolants exist for all small steps. -/
theorem sub_abstract_schemes_exist (hbot : NeverBot φ) (hSL : SL φ lamc g)
    (hH : AbstractHyp φ A κ) {x₀ : X} (hx₀ : x₀ ∈ ⋃ j, A j) {T : ℝ} (hT : 0 < T) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∃ (U : ℕ → X) (w : ℝ → X), U 0 = x₀ ∧
      IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U ∧ IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w := by
  have hx : x₀ ∈ dom φ := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx₀
    exact hH.subset_dom j hj
  have hc : φ x₀ ≤ (((φ x₀).toReal : ℝ) : EReal) :=
    le_of_eq (coe_toReal_of_mem_dom hbot hx).symm
  exact cp_abstract_schemes_exist_on hbot (neg_nonneg.2 (hSL.lam_nonpos _)) hH hx₀
    (hSL.isConvexitySet (cbar := g ((φ x₀).toReal)) le_rfl hc) hT

/-! ### Finite-energy data -/

omit [GeodesicSpace X] in
/-- **Extension from a core to all data of finite energy**, by the stability of solutions
(Sec2 `exists_limit_solution`, \cite[Thm. 3.5]{MuS20}).  Let `D` be a set of data from each of
which, on every level `C` containing it, there starts a curve satisfying `sub:eq-base` with a
constant `κ(C)`, and let every point of finite energy be the limit, in distance and in
energy, of points of `D`.  Then from every `x ∈ dom φ`, on every level `C > φ(x)`, there
starts a curve satisfying `sub:eq-base` with the constant `κ(C)`. -/
theorem finite_energy_of_core (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {D : Set X}
    {κc : ℝ → ℝ}
    (hcore : ∀ x ∈ D, ∀ C : ℝ, φ x ≤ (C : EReal) →
      ∃ u : ℝ → X, u 0 = x ∧ IsBaseSolution φ C (κc C) u)
    (hrec : ∀ x ∈ dom φ, ∃ xs : ℕ → X, (∀ m : ℕ, xs m ∈ D) ∧ Tendsto xs atTop (𝓝 x) ∧
      Tendsto (fun m => φ (xs m)) atTop (𝓝 (φ x)))
    {x : X} (hx : x ∈ dom φ) {C : ℝ} (hC : φ x < (C : EReal)) :
    ∃ u : ℝ → X, u 0 = x ∧ IsBaseSolution φ C (κc C) u := by
  obtain ⟨xs, hxs, hlim, hφ⟩ := hrec x hx
  have hev : ∀ᶠ m in atTop, φ (xs m) < (C : EReal) := (tendsto_order.1 hφ).2 _ hC
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hreg : ∀ m : ℕ, ∃ u : ℝ → X, u 0 = xs (m + N) ∧ IsBaseSolution φ C (κc C) u := fun m =>
    hcore _ (hxs (m + N)) C (le_of_lt (hN (m + N) (Nat.le_add_left _ _)))
  choose us hus0 hus using hreg
  have hψbot := neverBot_restrictTo hbot (sublevel φ C)
  have hψlsc := lowerSemicontinuous_restrictTo hlsc (isClosed_sublevel hlsc C)
  have hcomplete : ∀ c : ℝ, IsComplete (sublevel (restrictTo φ (sublevel φ C)) c) := fun c =>
    (hψlsc.isClosed_preimage (c : EReal)).isComplete
  obtain ⟨u, hu, hstart, -⟩ := exists_limit_solution hψbot hψlsc hcomplete
    (xs := fun m => xs (m + N)) ((tendsto_add_atTop_iff_nat N).2 hlim) (us := us)
    (fun m => ⟨(hus m).isEVISolution hbot hlsc, by
      have h1 := (hus m).startsAt
      rwa [hus0 m] at h1⟩)
  -- the limit curve, with the value `x` at time `0`
  classical
  obtain ⟨u', hu'⟩ : ∃ u' : ℝ → X, u' = fun t => if 0 < t then u t else x := ⟨_, rfl⟩
  have hu'pos : ∀ t : ℝ, 0 < t → u' t = u t := fun t ht => by
    rw [hu']
    simp [ht]
  have hu'0 : u' 0 = x := by
    rw [hu']
    simp
  have hsol' : IsEVISolution (restrictTo φ (sublevel φ C)) (κc C) u' := hu.congr hu'pos
  have hst' : StartsAt u' (u' 0) := by
    rw [hu'0]
    show Tendsto u' (𝓝[>] 0) (𝓝 x)
    refine Tendsto.congr' ?_ hstart
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hu'pos t ht).symm
  exact ⟨u', hu'0, isBaseSolution_of_isEVISolution hbot hlsc hsol' hst'
    (by rw [hu'0]; exact le_of_lt hC)⟩

/-- **Proof of Theorem `sub:abstract`, finite-energy data.**  For `x ∈ dom φ` and a level
`C > φ(x)` there is a curve `u` with `u 0 = x` satisfying `sub:eq-base` on `𝒳_C` with the
constant `Λ(C)`. -/
theorem finite_energy_data (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hSL : SL φ lamc g) (hH : AbstractHyp φ A κ) {x : X} (hx : x ∈ dom φ) {C : ℝ}
    (hC : φ x < (C : EReal)) :
    ∃ u : ℝ → X, u 0 = x ∧ IsBaseSolution φ C (Lam lamc g C) u :=
  finite_energy_of_core hbot hlsc (D := ⋃ j, A j) (κc := Lam lamc g)
    (fun x₀ hx₀ C hC => by
      obtain ⟨u, hu0, hu, -⟩ := regular_data hbot hlsc hSL hH hx₀ hC
      exact ⟨u, hu0, hu⟩) hH.A3 hx hC

end Generation

/-! ### Restoring the constant -/

/-- **Proof of Theorem `sub:abstract`, restoring the constant.**  Let `u` satisfy
`sub:eq-base` on the level `C` with some constant `κ`, let `c` be a level containing the
initial point, and let `g(c) ≤ C`.  Then `u` satisfies `sub:eq-base` on `𝒳_c` with the
constant `λ_c`.

The geodesic from `u(t)` to an observer `v ∈ 𝒳_c` stays in `𝒳_{g(c)} ⊆ 𝒳_C`, where the `EVI_κ`
of `u` is available, and (SL) gives the `λ_c`-convexity along it; this is Sec2
`ms_cor_3_12_observer`.  No continuity of `c ↦ λ_c` or of `g` is used. -/
theorem restore_constant [GeodesicSpace X] {φ : X → EReal} {lamc g : ℝ → ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g) {C κ c : ℝ}
    {u : ℝ → X} (h : IsBaseSolution φ C κ u) (hc : φ (u 0) ≤ (c : EReal)) (hgc : g c ≤ C) :
    IsBaseSolution φ c (lamc c) u := by
  have hcC : c ≤ C := (hSL.le_g c).trans hgc
  have hmem : ∀ t : ℝ, 0 ≤ t → u t ∈ sublevel φ c := fun t ht =>
    (h.energy_le_init hbot hlsc ht).trans hc
  have hψbot := neverBot_restrictTo hbot (sublevel φ C)
  have hψlsc := lowerSemicontinuous_restrictTo hlsc (isClosed_sublevel hlsc C)
  have hsol := h.isEVISolution hbot hlsc
  refine ⟨h.continuousOn, hmem, fun v hv s t hs hst => ?_⟩
  have hvC : v ∈ sublevel φ C := sublevel_mono φ hcC hv
  have hv' : v ∈ dom (restrictTo φ (sublevel φ C)) := by
    rw [dom_restrictTo]
    exact ⟨hvC, sublevel_subset_dom φ C hvC⟩
  -- convexity with the constant `λ_c` along the geodesics from the curve to the observer
  have hconv : ∀ x : ℝ, 0 < x → ∃ γ : ℝ → X, IsGeodesicBetween γ (u x) v ∧
      EndpointInequality (restrictTo φ (sublevel φ C)) (lamc c) γ := by
    intro x hx
    obtain ⟨γ, hγ⟩ := GeodesicSpace.exists_geodesic (u x) v
    have h0 : γ 0 ∈ sublevel φ c := by rw [hγ.2.1]; exact hmem x hx.le
    have h1 : γ 1 ∈ sublevel φ c := by rw [hγ.2.2]; exact hv
    have hγC : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ sublevel φ C := fun θ hθ =>
      sublevel_mono φ hgc (hSL.energy_le c γ hγ.1 h0 h1 θ hθ)
    refine ⟨γ, hγ, fun _ _ θ hθ => ?_⟩
    rw [restrictTo_of_mem (hγC θ hθ), restrictTo_of_mem (hγC 0 zero_mem_unit),
      restrictTo_of_mem (hγC 1 one_mem_unit)]
    exact hSL.endpointInequality hγ.1 h0 h1 (sublevel_subset_dom φ c h0)
      (sublevel_subset_dom φ c h1) θ hθ
  have hpos : ∀ s' : ℝ, 0 < s' → s' < t → EVIInequality φ (lamc c) u v s' t := by
    intro s' hs' hs't
    have key := ms_cor_3_12_observer hψbot hψlsc hsol hv' hconv hs' hs't
    exact (eviInequality_restrictTo_iff hs't.le
      (fun r hr => h.mem r (hs'.le.trans hr.1)) hvC).1 key
  rcases eq_or_lt_of_le hs with h1 | h1
  · rw [← h1]
    have ht : 0 < t := by rw [h1]; exact hst
    exact eviInequality_zero_of_pos ht (h.continuousOn.mono Icc_subset_Ici_self)
      (h.intervalIntegrable hbot hlsc le_rfl ht.le) hpos
  · exact hpos s h1 hst

/-- **From curves satisfying `sub:eq-base` with some constants to sublevel solutions.**  Let
(SL) hold in a geodesic space, let `C ↦ κ(C)` be non-increasing, and suppose that from every
`x ∈ dom φ`, on every level `C > φ(x)`, there starts a curve satisfying `sub:eq-base` with
the constant `κ(C)`.  Then from every point of finite energy there starts a sublevel
solution (with the constants `λ_c` of (SL)).  The curves on different levels coincide by
uniqueness, and the constant is restored by `restore_constant`. -/
theorem exists_sublevelSolution_of_base [GeodesicSpace X] {φ : X → EReal} {lamc g : ℝ → ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g) {κc : ℝ → ℝ}
    (hκ : Antitone κc)
    (hfin : ∀ x ∈ dom φ, ∀ C : ℝ, φ x < (C : EReal) →
      ∃ u : ℝ → X, u 0 = x ∧ IsBaseSolution φ C (κc C) u)
    {x : X} (hx : x ∈ dom φ) : ∃ u : ℝ → X, u 0 = x ∧ IsSublevelSolution φ lamc u := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (φ x).toReal := ⟨_, rfl⟩
  have hφx : φ x = (c₀ : EReal) := by
    rw [hc₀]
    exact (coe_toReal_of_mem_dom hbot hx).symm
  have hlt : φ x < ((c₀ + 1 : ℝ) : EReal) := by
    rw [hφx]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨u, hu0, hu⟩ := hfin x hx _ hlt
  have hen : ∀ t : ℝ, 0 ≤ t → φ (u t) ≤ φ (u 0) := fun t ht => hu.energy_le_init hbot hlsc ht
  refine ⟨u, hu0, hu.continuousOn, by rw [hu0]; exact hx, hen, fun c hc v hv s t hs hst => ?_⟩
  rw [hu0, hφx] at hc
  -- a curve satisfying `sub:eq-base` on a level above `g(c)`
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = max (g c) c₀ + 1 := ⟨_, rfl⟩
  have hgC : g c ≤ C₁ := by
    rw [hC₁]
    linarith [le_max_left (g c) c₀]
  have hcC : c₀ + 1 ≤ C₁ := by
    rw [hC₁]
    linarith [le_max_right (g c) c₀]
  have hlt₁ : φ x < (C₁ : EReal) := by
    rw [hφx]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨u₁, hu₁0, hu₁⟩ := hfin x hx _ hlt₁
  -- the two curves coincide: both satisfy `sub:eq-base` on `𝒳_{c₀+1}` with `κ(C₁)`
  have hmem₁ : ∀ t : ℝ, 0 ≤ t → u₁ t ∈ sublevel φ (c₀ + 1) := fun t ht => by
    have h1 := hu₁.energy_le_init hbot hlsc ht
    rw [hu₁0] at h1
    exact h1.trans (le_of_lt hlt)
  have hA : IsBaseSolution φ (c₀ + 1) (κc C₁) u₁ := hu₁.mono_level hcC hmem₁
  have hB : IsBaseSolution φ (c₀ + 1) (κc C₁) u := hu.mono_lam hbot hlsc (hκ hcC)
  have heq : ∀ r : ℝ, 0 ≤ r → u r = u₁ r := fun r hr =>
    hB.eq_of_init hbot hlsc hA (by rw [hu0, hu₁0]) hr
  -- restoring the constant on the level `c`
  have hres := restore_constant hbot hlsc hSL hu₁ (c := c) (by rw [hu₁0, hφx]; exact hc) hgC
  exact (eviInequality_congr hst.le (fun r hr => heq r (hs.trans hr.1))).2
    (hres.evi v hv s t hs hst)

/-- **The flow from the solutions.**  Let `φ : X → (-∞,+∞]` be lower semicontinuous and
suppose that from every point of finite energy there starts a sublevel solution.  Then there
is a family of maps `S t`, `t ≥ 0`, on `dom φ` with the properties (i)–(iv) of Theorem
`sub:abstract`, and it is unique.  Only Lemma `sub:restrict` is used (contraction and
uniqueness on a sublevel, time shifts); neither (SL) nor completeness nor the geodesic
property enters here. -/
theorem sub_flow_of_solutions {φ : X → EReal} {lamc : ℝ → ℝ} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ)
    (hex : ∀ x ∈ dom φ, ∃ u : ℝ → X, u 0 = x ∧ IsSublevelSolution φ lamc u) :
    ∃ S : ℝ → X → X,
      (∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t : ℝ => S t x)) ∧
      (∀ c : ℝ, ∀ x ∈ sublevel φ c, ∀ y ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
        dist (S t x) (S t y) ≤ Real.exp (-lamc c * t) * dist x y) ∧
      (∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x)) ∧
      (∀ x ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b x) ≤ φ (S a x)) ∧
      (∀ c : ℝ, ∀ u : ℝ → X, IsBaseSolution φ c (lamc c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ S' : ℝ → X → X,
        (∀ x ∈ dom φ, S' 0 x = x ∧ IsSublevelSolution φ lamc (fun t : ℝ => S' t x)) →
        ∀ x ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t x = S t x) := by
  have key : ∀ x : X, ∃ u : ℝ → X, x ∈ dom φ → u 0 = x ∧ IsSublevelSolution φ lamc u :=
    fun x => by
      by_cases hx : x ∈ dom φ
      · obtain ⟨u, h1, h2⟩ := hex x hx
        exact ⟨u, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨fun _ => x, fun h => absurd h hx⟩
  choose F hF using key
  have hlevel : ∀ x ∈ dom φ, ∃ c : ℝ, φ x = (c : EReal) := fun x hx =>
    ⟨(φ x).toReal, (coe_toReal_of_mem_dom hbot hx).symm⟩
  -- the trajectory from `x` satisfies `sub:eq-base` on every level `c ≥ φ(x)` with `λ_c`
  have hbase : ∀ x ∈ dom φ, ∀ c : ℝ, φ x ≤ (c : EReal) →
      IsBaseSolution φ c (lamc c) (F x) := fun x hx c hc =>
    (hF x hx).2.isBaseSolution (by rw [(hF x hx).1]; exact hc)
  have huniq : ∀ c : ℝ, ∀ u : ℝ → X, IsBaseSolution φ c (lamc c) u →
      ∀ t : ℝ, 0 ≤ t → u t = F (u 0) t := fun c u hu t ht => by
    have hx : u 0 ∈ dom φ := hu.mem_dom le_rfl
    exact hu.eq_of_init hbot hlsc (hbase (u 0) hx c (hu.mem 0 le_rfl)) ((hF (u 0) hx).1).symm ht
  refine ⟨fun t x => F x t, fun x hx => hF x hx, ?_, ?_, ?_, huniq, ?_⟩
  · intro c x hx y hy t ht
    have hxd := sublevel_subset_dom φ c hx
    have hyd := sublevel_subset_dom φ c hy
    have h := (hbase x hxd c hx).dist_le hbot hlsc (hbase y hyd c hy) le_rfl ht
    rw [sub_zero, (hF x hxd).1, (hF y hyd).1] at h
    exact h
  · intro x hx s t hs ht
    obtain ⟨c, hc⟩ := hlevel x hx
    have hsh := (hbase x hx c (le_of_eq hc)).shift hbot hlsc hs
    have h := huniq c _ hsh t ht
    simp only [zero_add] at h
    exact h
  · exact fun x hx a b ha hab => (hF x hx).2.energy_antitone hbot hlsc ha hab
  · intro S' hS' x hx t ht
    obtain ⟨c, hc⟩ := hlevel x hx
    have hb : IsBaseSolution φ c (lamc c) (fun t : ℝ => S' t x) :=
      (hS' x hx).2.isBaseSolution (by
        show φ (S' 0 x) ≤ (c : EReal)
        rw [(hS' x hx).1]
        exact le_of_eq hc)
    have h := huniq c _ hb t ht
    simp only [(hS' x hx).1] at h
    exact h

section Theorem

variable [CompleteSpace X] [GeodesicSpace X] {φ : X → EReal} {lamc g : ℝ → ℝ} {A : ℕ → Set X}
  {κ : ℕ → ℝ}

/-- From every point of finite energy there starts a sublevel solution. -/
theorem exists_sublevelSolution (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hSL : SL φ lamc g) (hH : AbstractHyp φ A κ) {x : X} (hx : x ∈ dom φ) :
    ∃ u : ℝ → X, u 0 = x ∧ IsSublevelSolution φ lamc u :=
  exists_sublevelSolution_of_base hbot hlsc hSL (Lam_antitone hSL)
    (fun _ hy _ hC => finite_energy_data hbot hlsc hSL hH hy hC) hx

/-- **Theorem `sub:abstract`: generation under sublevel semiconvexity.**  Let `(X, d)` be a
complete geodesic metric space, `φ : X → (-∞,+∞]` lower semicontinuous with (SL), and let
`A j`, `κ j` satisfy (A1)–(A3) (`AbstractHyp`, with derivative-only A1).
Then there is a family of maps `S t`,
`t ≥ 0`, on `dom φ` such that

* (i) for every `x ∈ dom φ`, `S 0 x = x` and `t ↦ S t x` is a sublevel solution
  (Definition `sub:def-sol`): continuous, `φ(S_t x) ≤ φ(x)`, and `sub:eq-EVI` with the
  constant `λ_c` for every `c ≥ φ(x)` and every observer in `𝒳_c`;
* (ii) `d(S_t x, S_t y) ≤ e^{-λ_c t} d(x, y)` for `x, y ∈ 𝒳_c` (`sub:eq-contr`);
* (iii) `S_{t+s} = S_t S_s`, and `t ↦ φ(S_t x)` is non-increasing;
* (iv) a continuous curve `u : [0,∞) → 𝒳_c` that satisfies `sub:eq-EVI` for one value of `c`
  and all observers in `𝒳_c` is `t ↦ S_t (u 0)`;
* (v) for regular `x₀`, all geodesic interpolants of all exact schemes started at `x₀`
  converge to `t ↦ S_t x₀` uniformly on `[0,T]`, with `d ≤ C √τ` for `τ ≤ τ₁`;
* the family is unique: every family with property (i) coincides with it on `dom φ`. -/
theorem sub_abstract (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g)
    (hH : AbstractHyp φ A κ) :
    ∃ S : ℝ → X → X,
      (∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t : ℝ => S t x)) ∧
      (∀ c : ℝ, ∀ x ∈ sublevel φ c, ∀ y ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
        dist (S t x) (S t y) ≤ Real.exp (-lamc c * t) * dist x y) ∧
      (∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x)) ∧
      (∀ x ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b x) ≤ φ (S a x)) ∧
      (∀ c : ℝ, ∀ u : ℝ → X, IsBaseSolution φ c (lamc c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ x₀ ∈ ⋃ j, A j, ∀ T : ℝ, 0 < T → ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
        ∀ U : ℕ → X, U 0 = x₀ → IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U → ∀ w : ℝ → X,
          IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w → ∀ t ∈ Icc (0 : ℝ) T,
            dist (w t) (S t x₀) ≤ C * Real.sqrt τ) ∧
      (∀ S' : ℝ → X → X,
        (∀ x ∈ dom φ, S' 0 x = x ∧ IsSublevelSolution φ lamc (fun t : ℝ => S' t x)) →
        ∀ x ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t x = S t x) := by
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := sub_flow_of_solutions hbot hlsc
    (fun x hx => exists_sublevelSolution hbot hlsc hSL hH hx)
  refine ⟨S, h1, h2, h3, h4, h5, ?_, h6⟩
  intro x₀ hx₀ T hT
  have hx : x₀ ∈ dom φ := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx₀
    exact hH.subset_dom j hj
  obtain ⟨c, hc⟩ : ∃ c : ℝ, φ x₀ = (c : EReal) :=
    ⟨(φ x₀).toReal, (coe_toReal_of_mem_dom hbot hx).symm⟩
  obtain ⟨u, hu0, hu, hconv⟩ := regular_data hbot hlsc hSL hH hx₀ (le_of_eq hc)
  have hS : IsBaseSolution φ c (lamc c) (fun t : ℝ => S t x₀) :=
    (h1 x₀ hx).2.isBaseSolution (by
      show φ (S 0 x₀) ≤ (c : EReal)
      rw [(h1 x₀ hx).1]
      exact le_of_eq hc)
  have hB := hS.mono_lam hbot hlsc (Lam_le hSL c)
  have heq : ∀ t : ℝ, 0 ≤ t → u t = S t x₀ := fun t ht =>
    hu.eq_of_init hbot hlsc hB (by rw [hu0]; exact ((h1 x₀ hx).1).symm) ht
  obtain ⟨C, τ₁, hτ₁, hC⟩ := hconv T hT
  refine ⟨C, τ₁, hτ₁, fun τ hτ hle U hU0 hsch w hw t ht => ?_⟩
  rw [← heq t ht.1]
  exact hC τ hτ hle U hU0 hsch w hw t ht

end Theorem

end EVIPaper.Sec8
