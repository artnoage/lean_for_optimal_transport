module

/- Part of the formalisation of the CurvatureSign project: locality of EVI flows (local flows
   on closed neighbourhoods give a global flow).
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import CurvatureSign.Flows.LocalShortening
public import CurvatureSign.Flows.LocalLimit

/-!
# Locality of EVI flows

Let `X` be a complete geodesic metric space and `φ : X → (-∞, +∞]` lower semicontinuous, with
nonempty domain, and `λ`-convex in the sense of `MSConvex`: any two points of `dom φ` are joined
by a geodesic along which the endpoint inequality holds. Suppose every `x ∈ dom φ` lies in the
interior of a closed set `K` such that the restriction `φ|_K` has `EVI_λ` solutions on `K` from
every point of `dom φ ∩ K` (`IsEVISolution (restrictTop φ K) lam`: values in `dom φ ∩ K`,
observers in `dom φ ∩ K`). Then `φ` has an `EVI_λ` flow on `closure (dom φ)`, and every `EVI_λ`
solution starting in `closure (dom φ)` is a trajectory of it (`evi_flow_of_local`).

## Proof

1. **Observer shortening** (`eviInequality_of_restrictTop`): while a solution of `φ|_K` stays in
   the interior of `K`, it satisfies the EVI of `φ` for every observer in `dom φ`.
2. **Local solutions** (`exists_upTo_local`): from every `y ∈ dom φ` there is a solution of `φ`
   on a short interval `[0, δ]` (`IsEVISolutionUpTo`), namely the solution of `φ|_K` while it
   stays in the interior of `K`.
3. **Uniqueness** (`IsEVISolutionUpTo.unique`): two solutions on `[0, T]` from the same point
   coincide. The set of times where they agree is closed; at such a time `x` both stay in the
   interior of the set `K` of `u₁ x` for a while, and each, continued by a solution of `φ|_K`
   (`exists_restrictTop_extension`), is a solution of `φ|_K` on `(0, ∞)`. Uniqueness for
   `φ|_K` (`evi_unique`) makes them agree after `x`.
4. **Continuation** (`exists_isEVISolution_of_local`): let `T*` be the supremum of the times `T`
   with a solution on `[0, T]` from `x₀`. By uniqueness these solutions form one curve on
   `[0, T*)`. If `T* < ∞`, the quadratic lower bound and Gronwall bound the curve, the EVI for the
   observer `u s` makes it uniformly continuous, and it has a limit at `T*` in `dom φ`
   (`exists_upTo_of_forall_lt`); a local solution from the limit extends it beyond `T*`, a
   contradiction. So there are solutions on every `[0, T]`, hence a solution on `(0, ∞)`.
5. **Extension** (`evi_flow_of_local`): Muratori–Savaré Cor. 3.8 (`msCor38`) with `D₀ = dom φ`
   gives the flow on `closure (dom φ)`, the sublevels being complete since `φ` is lower
   semicontinuous and `X` is complete; uniqueness is `msUnique`.

Convexity enters only through the endpoint inequality along one geodesic: in the quadratic lower
bound, and in observer shortening. The hypothesis on `K` is used only at points of the interior
of `K`.
-/

@[expose] public section

namespace CurvatureSign.Flows

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ}

/-- The locality hypothesis of `evi_flow_of_local`: every point of `dom φ` is in the interior of
a closed set `K` on which `φ|_K` has `EVI_λ` solutions from every point of `dom φ ∩ K`. -/
def LocalEVIHyp (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ x ∈ dom φ, ∃ K : Set X, IsClosed K ∧ x ∈ interior K ∧
    ∀ y ∈ dom φ ∩ K, ∃ u : ℝ → X, IsEVISolution (restrictTop φ K) lam u ∧ StartsAt u y

/-- **Local solutions.** From every point of `dom φ` there is a solution of `φ` on a short time
interval. -/
theorem exists_upTo_local (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : MSConvex φ lam) (hloc : LocalEVIHyp φ lam) {y : X} (hy : y ∈ dom φ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ v : ℝ → X, v 0 = y ∧ IsEVISolutionUpTo φ lam δ v := by
  obtain ⟨K, hK, hyK, hsol⟩ := hloc y hy
  obtain ⟨v, hv, hst⟩ := hsol y ⟨hy, interior_subset hyK⟩
  have hbotψ := neverBot_restrictTop hbot K
  have hlscψ := lowerSemicontinuous_restrictTop hlsc hK
  have hyψ : y ∈ dom (restrictTop φ K) := by
    rw [dom_restrictTop]
    exact ⟨hy, interior_subset hyK⟩
  set v' : ℝ → X := fun t => if t ≤ 0 then y else v t with hv'def
  have hv'0 : v' 0 = y := by simp [hv'def]
  have hvp : ∀ t, 0 < t → v' t = v t := fun t ht => by simp [hv'def, not_le.2 ht]
  have hU : ∀ T : ℝ, IsEVISolutionUpTo (restrictTop φ K) lam T v' :=
    IsEVISolutionUpTo.of_isEVISolution hbotψ hlscψ hv hyψ hst
  -- a time interval during which the solution stays in the interior of `K`
  have hcw : ContinuousWithinAt v' (Icc 0 1) 0 := (hU 1).continuousOn 0 ⟨le_rfl, zero_le_one⟩
  have hev : v' ⁻¹' interior K ∈ 𝓝[≥] (0 : ℝ) := by
    rw [← nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
    exact hcw.preimage_mem_nhdsWithin (by rw [hv'0]; exact isOpen_interior.mem_nhds hyK)
  obtain ⟨u', hu', hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hu'0 : (0 : ℝ) < u' := hu'
  set δ : ℝ := u' / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hin : ∀ t ∈ Icc 0 δ, v' t ∈ interior K := fun t ht => hsub ⟨ht.1, by linarith [ht.2]⟩
  have hEq : ∀ t ∈ Icc 0 δ, restrictTop φ K (v' t) = φ (v' t) :=
    fun t ht => restrictTop_of_mem (interior_subset (hin t ht))
  have hUδ := hU δ
  have hmem : ∀ t ∈ Icc 0 δ, v' t ∈ dom φ := fun t ht => by
    have := hUδ.mem_dom t ht
    rw [dom_restrictTop] at this
    exact this.1
  have hanti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ δ → φ (v' b) ≤ φ (v' a) := by
    intro a b ha hab hb
    rw [← hEq a ⟨ha, hab.trans hb⟩, ← hEq b ⟨ha.trans hab, hb⟩]
    exact hUδ.energy_anti a b ha hab hb
  have hpos : ∀ w ∈ dom φ, ∀ s t : ℝ, 0 < s → s < t → t ≤ δ → EVIInequality φ lam v' w s t := by
    intro w hw' s t hs hst ht
    have h1 := eviInequality_of_restrictTop hbot hlsc hK hv hw' hs hst
      (fun x hx => by
        rw [← hvp x (hs.trans_le hx.1)]
        exact hin x ⟨(hs.trans_le hx.1).le, hx.2.le.trans ht⟩)
      (fun x hx => by
        have hx0 : 0 < x := hs.trans_le hx.1
        have hvx : v x ∈ dom φ := by
          rw [← hvp x hx0]
          exact hmem x ⟨hx0.le, hx.2.le.trans ht⟩
        exact hw (v x) hvx w hw')
    exact eviInequality_congr hst.le (fun r hr => hvp r (hs.trans_le hr.1)) h1
  refine ⟨δ, hδ0, v', hv'0, hmem, hUδ.continuousOn, hanti, fun w hw' s t hs hst ht => ?_⟩
  rcases eq_or_lt_of_le hs with e | e
  · subst e
    exact eviInequality_of_tendsto hst (hUδ.continuousOn.mono (Icc_subset_Icc le_rfl ht))
      (intervalIntegrable_energy_of_anti hbot hst.le (fun r hr => hmem r ⟨hr.1, hr.2.trans ht⟩)
        (fun a b ha hab hb => hanti a b ha hab (hb.trans ht)))
      (fun s' t' hs' hst' ht' => hpos w hw' s' t' hs' hst' (ht'.le.trans ht))
  · exact hpos w hw' s t e hst ht

/-- A solution of `φ` on `[0, ε]` with values in a closed set `K`, continued by a solution of
`φ|_K` from its end point, is a solution of `φ|_K` on `(0, ∞)`. -/
theorem exists_restrictTop_extension (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {K : Set X} (hK : IsClosed K)
    (hsol : ∀ y ∈ dom φ ∩ K, ∃ u : ℝ → X, IsEVISolution (restrictTop φ K) lam u ∧ StartsAt u y)
    {ε : ℝ} (hε : 0 ≤ ε) {u : ℝ → X} (hu : IsEVISolutionUpTo φ lam ε u)
    (huK : ∀ t ∈ Icc 0 ε, u t ∈ K) :
    ∃ g : ℝ → X, IsEVISolution (restrictTop φ K) lam g ∧ StartsAt g (u 0) ∧
      ∀ t ∈ Icc 0 ε, g t = u t := by
  have hbotψ := neverBot_restrictTop hbot K
  have hlscψ := lowerSemicontinuous_restrictTop hlsc hK
  have hψu := hu.restrict huK
  have hyK : u ε ∈ dom φ ∩ K := ⟨hu.mem_dom ε ⟨hε, le_rfl⟩, huK ε ⟨hε, le_rfl⟩⟩
  obtain ⟨v, hv, hst⟩ := hsol (u ε) hyK
  have hyψ : u ε ∈ dom (restrictTop φ K) := by
    rw [dom_restrictTop]
    exact hyK
  have hV := IsEVISolutionUpTo.of_isEVISolution hbotψ hlscψ hv hyψ hst
  set g : ℝ → X := fun t => if t ≤ ε then u t else (fun t => if t ≤ 0 then u ε else v t) (t - ε)
    with hgdef
  have hg : ∀ T : ℝ, 0 ≤ T → IsEVISolutionUpTo (restrictTop φ K) lam T g := by
    intro T hT
    have h1 := IsEVISolutionUpTo.glue hbotψ hψu (hV T) hε hT (by simp)
    exact h1.mono (by linarith)
  obtain ⟨hgsol, hgst⟩ := isEVISolution_of_upTo hbotψ hg
  have hgu : ∀ t ∈ Icc 0 ε, g t = u t := fun t ht => by simp [hgdef, ht.2]
  refine ⟨g, hgsol, ?_, hgu⟩
  rw [hgu 0 ⟨le_rfl, hε⟩] at hgst
  exact hgst

namespace IsEVISolutionUpTo

/-- **Uniqueness** of solutions on `[0, T]` with the same initial point. -/
theorem unique (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hloc : LocalEVIHyp φ lam)
    {T : ℝ} {u₁ u₂ : ℝ → X} (h₁ : IsEVISolutionUpTo φ lam T u₁)
    (h₂ : IsEVISolutionUpTo φ lam T u₂) (h0 : u₁ 0 = u₂ 0) :
    ∀ t ∈ Icc 0 T, u₁ t = u₂ t := by
  set S : Set ℝ := {t | u₁ t = u₂ t} with hSdef
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    have := ContinuousOn.preimage_isClosed_of_isClosed (h₁.continuousOn.prodMk h₂.continuousOn)
      isClosed_Icc isClosed_diagonal
    rw [inter_comm]
    exact this
  intro t ht
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed h0 (fun x hx => ?_) ht
  obtain ⟨hxS, hx0, hxT⟩ := hx
  have hxS' : u₁ x = u₂ x := hxS
  have hz : u₁ x ∈ dom φ := h₁.mem_dom x ⟨hx0, hxT.le⟩
  obtain ⟨K, hK, hzK, hsol⟩ := hloc (u₁ x) hz
  -- a time interval after `x` during which both curves stay in the interior of `K`
  have hn1 : u₁ ⁻¹' interior K ∈ 𝓝[Icc 0 T] x :=
    (h₁.continuousOn x ⟨hx0, hxT.le⟩).preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hzK)
  have hn2 : u₂ ⁻¹' interior K ∈ 𝓝[Icc 0 T] x :=
    (h₂.continuousOn x ⟨hx0, hxT.le⟩).preimage_mem_nhdsWithin
      (by rw [← hxS']; exact isOpen_interior.mem_nhds hzK)
  have hle : 𝓝[≥] x ≤ 𝓝[Icc 0 T] x := by
    rw [← nhdsWithin_Icc_eq_nhdsGE hxT]
    exact nhdsWithin_mono x (Icc_subset_Icc hx0 le_rfl)
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (hle (inter_mem hn1 hn2))
  have hb' : x < b := hb
  set ε : ℝ := min ((b - x) / 2) (T - x) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hεb : x + ε < b := by
    have : ε ≤ (b - x) / 2 := min_le_left _ _
    linarith
  have hεT : ε ≤ T - x := min_le_right _ _
  have hin : ∀ r ∈ Icc 0 ε, u₁ (r + x) ∈ interior K ∧ u₂ (r + x) ∈ interior K := fun r hr =>
    hsub ⟨by linarith [hr.1], by linarith [hr.2]⟩
  -- the two curves after `x`, continued as solutions of `φ|_K`
  have k1 := (h₁.shift hx0).mono hεT
  have k2 := (h₂.shift hx0).mono hεT
  obtain ⟨g₁, hg₁, hs₁, he₁⟩ := exists_restrictTop_extension hbot hlsc hK hsol hε0.le k1
    (fun r hr => interior_subset (hin r hr).1)
  obtain ⟨g₂, hg₂, hs₂, he₂⟩ := exists_restrictTop_extension hbot hlsc hK hsol hε0.le k2
    (fun r hr => interior_subset (hin r hr).2)
  simp only [zero_add] at hs₁ hs₂
  rw [← hxS'] at hs₂
  have heq : ∀ r : ℝ, 0 < r → g₁ r = g₂ r := fun r hr => evi_unique hg₁ hg₂ hs₁ hs₂ hr
  refine mem_of_superset (Ioo_mem_nhdsGT (by linarith : x < x + ε)) fun r hr => ?_
  have hr0 : r - x ∈ Icc 0 ε := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have a1 := he₁ (r - x) hr0
  have a2 := he₂ (r - x) hr0
  simp only [sub_add_cancel] at a1 a2
  show u₁ r = u₂ r
  rw [← a1, ← a2]
  exact heq (r - x) (by linarith [hr.1])

end IsEVISolutionUpTo

/-- **Global solutions.** In a complete space, from every point of `dom φ` there is an `EVI_λ`
solution of `φ`. -/
theorem exists_isEVISolution_of_local [CompleteSpace X] (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam)
    (hloc : LocalEVIHyp φ lam) {x₀ : X} (hx₀ : x₀ ∈ dom φ) :
    ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x₀ := by
  have : Nonempty X := ⟨x₀⟩
  set G : Set ℝ := {T | 0 ≤ T ∧ ∃ u : ℝ → X, u 0 = x₀ ∧ IsEVISolutionUpTo φ lam T u} with hG
  have hdown : ∀ T ∈ G, ∀ T' : ℝ, 0 ≤ T' → T' ≤ T → T' ∈ G := by
    rintro T ⟨-, u, hu0, hu⟩ T' hT' hle
    exact ⟨hT', u, hu0, hu.mono hle⟩
  -- a family of solutions with a common initial point is one curve
  have hcoh : ∀ (U : ℝ → ℝ → X) (τ : ℝ → ℝ) (T : ℝ),
      (∀ r ∈ Icc 0 T, U (τ r) 0 = x₀ ∧ IsEVISolutionUpTo φ lam (τ r) (U (τ r)) ∧ r ≤ τ r) →
      U T 0 = x₀ → IsEVISolutionUpTo φ lam T (U T) →
      IsEVISolutionUpTo φ lam T (fun r => U (τ r) r) := by
    intro U τ T hτ hU0 hUT
    refine hUT.congr fun r hr => ?_
    obtain ⟨h0, hsol, hle⟩ := hτ r hr
    exact IsEVISolutionUpTo.unique hbot hlsc hloc (hsol.mono hle) (hUT.mono hr.2)
      (h0.trans hU0.symm) r ⟨hr.1, le_rfl⟩
  have hall : ∀ T : ℝ, 0 ≤ T → T ∈ G := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T₀, hT₀, hT₀G⟩ := hcon
    have hbdd : ∀ T ∈ G, T < T₀ := fun T hT =>
      lt_of_not_ge fun h => hT₀G (hdown T hT T₀ hT₀ h)
    obtain ⟨δ, hδ, v, hv0, hv⟩ := exists_upTo_local hbot hlsc hw hloc hx₀
    have hδG : δ ∈ G := ⟨hδ.le, v, hv0, hv⟩
    have hne : G.Nonempty := ⟨δ, hδG⟩
    have hbddA : BddAbove G := ⟨T₀, fun T hT => (hbdd T hT).le⟩
    set Ts : ℝ := sSup G with hTs
    have hTs0 : 0 < Ts := lt_of_lt_of_le hδ (le_csSup hbddA hδG)
    have hlt : ∀ T : ℝ, 0 ≤ T → T < Ts → T ∈ G := by
      intro T hT hTlt
      obtain ⟨T', hT'G, hTT'⟩ := exists_lt_of_lt_csSup hne hTlt
      exact hdown T' hT'G T hT hTT'.le
    have hGex : ∀ T : ℝ, T ∈ G → ∃ u : ℝ → X, u 0 = x₀ ∧ IsEVISolutionUpTo φ lam T u :=
      fun T h => h.2
    choose! U hU0 hU using hGex
    -- the solutions on `[0, T]`, `T < Ts`, form one curve
    have hu : ∀ T : ℝ, 0 ≤ T → T < Ts →
        IsEVISolutionUpTo φ lam T (fun r => U ((r + Ts) / 2) r) := by
      intro T hT hTlt
      have hTG := hlt T hT hTlt
      refine hcoh U (fun r => (r + Ts) / 2) T (fun r hr => ?_) (hU0 T hTG) (hU T hTG)
      have hrG : (r + Ts) / 2 ∈ G := hlt _ (by linarith [hr.1]) (by linarith [hr.2])
      exact ⟨hU0 _ hrG, hU _ hrG, by linarith [hr.2]⟩
    have hu0 : U ((0 + Ts) / 2) 0 = x₀ := hU0 _ (hlt _ (by linarith) (by linarith))
    obtain ⟨y, hy⟩ := exists_upTo_of_forall_lt hbot hlsc hw
      (u := fun r => U ((r + Ts) / 2) r) (by rw [hu0]; exact hx₀) hTs0 hu
    have hy0 : (fun t => if t < Ts then U ((t + Ts) / 2) t else y) 0 = x₀ := by
      simp only [hTs0, ↓reduceIte]
      exact hu0
    -- a local solution from the end point extends the solution beyond `Ts`
    obtain ⟨δ', hδ', v', hv'0, hv'⟩ :=
      exists_upTo_local hbot hlsc hw hloc (hy.mem_dom Ts ⟨hTs0.le, le_rfl⟩)
    have hglue := IsEVISolutionUpTo.glue hbot hy hv' hTs0.le hδ'.le hv'0
    have hG' : Ts + δ' ∈ G :=
      ⟨by linarith, _, by simp only [hTs0.le, ↓reduceIte]; exact hy0, hglue⟩
    have := le_csSup hbddA hG'
    linarith
  -- one curve on `[0, ∞)`
  have hGex : ∀ T : ℝ, 0 ≤ T → ∃ u : ℝ → X, u 0 = x₀ ∧ IsEVISolutionUpTo φ lam T u :=
    fun T hT => (hall T hT).2
  choose! U hU0 hU using hGex
  have hu : ∀ T : ℝ, 0 ≤ T → IsEVISolutionUpTo φ lam T (fun r => U (max r 0) r) :=
    fun T hT => hcoh U (fun r => max r 0) T
      (fun r _ => ⟨hU0 _ (le_max_right _ _), hU _ (le_max_right _ _), le_max_left _ _⟩)
      (hU0 T hT) (hU T hT)
  obtain ⟨hsol, hst⟩ := isEVISolution_of_upTo hbot hu
  refine ⟨_, hsol, ?_⟩
  have h0 : U (max 0 0) 0 = x₀ := hU0 _ (le_max_right _ _)
  rw [h0] at hst
  exact hst

/-- **Locality of EVI flows.** Let `X` be a complete geodesic space and `φ : X → (-∞, +∞]` lower
semicontinuous with nonempty domain and `λ`-convex in the sense of `MSConvex` (the endpoint
inequality along one geodesic between any two points of its domain). If every point of `dom φ`
is in the interior of a closed set `K` such that `φ|_K` has `EVI_λ` solutions on `K` from every
point of `dom φ ∩ K`, then `φ` has an `EVI_λ` flow `S` on
`closure (dom φ)`, and every `EVI_λ` solution starting at a point `x` of `closure (dom φ)` is
`t ↦ S t x`. -/
theorem evi_flow_of_local {X : Type*} [MetricSpace X] [CompleteSpace X] [GeodesicSpace X]
    {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hdom : (dom φ).Nonempty)
    (hw : MSConvex φ lam)
    (hloc : ∀ x ∈ dom φ, ∃ K : Set X, IsClosed K ∧ x ∈ interior K ∧
      ∀ y ∈ dom φ ∩ K, ∃ u : ℝ → X, IsEVISolution (restrictTop φ K) lam u ∧ StartsAt u y) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      ∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x := by
  -- the nonemptiness of the domain is not needed
  obtain ⟨-, -⟩ := hdom
  have hsol : ∀ x ∈ dom φ, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x :=
    fun x hx => exists_isEVISolution_of_local hbot hlsc hw hloc hx
  have hcomplete : ∀ c : ℝ, IsComplete (sublevel φ c) := fun c =>
    (hlsc.isClosed_preimage (c : EReal)).isComplete
  obtain ⟨S, hS⟩ := msCor38 φ lam hbot (dom φ) subset_closure hcomplete hsol
  have hclos : closure (trajSet φ lam (dom φ)) = closure (dom φ) := by
    apply Subset.antisymm
    · apply closure_mono
      rintro y (hy | ⟨x, -, u, hu, -, t, ht, rfl⟩)
      · exact hy
      · exact hu.mem_dom t ht
    · exact closure_mono subset_union_left
  rw [hclos] at hS
  refine ⟨S, hS, fun x hx u hu hst t ht => ?_⟩
  exact msUnique φ lam u (fun t => S t x) x hu (hS.solution x hx) hst (hS.startsAt x hx) t ht

end CurvatureSign.Flows
