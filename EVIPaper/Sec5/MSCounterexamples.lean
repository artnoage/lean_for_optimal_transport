module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.RealTools
public import EVIPaper.Sec3.Planar
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec5.Compact

/-!
# Section 5: why the statements of Muratori–Savaré need `φ > -∞` and lower semicontinuity

The interfaces `MSCor312`, `MSThm310` of `Sec5/Generation.lean` and `MSErrorEstimate` of
`Sec5/Compact.lean` were first stated for an arbitrary `φ : X → EReal`.  In the integral
formulation of EVI used in this development (with `(φ ·).toReal` under the integral) they are
**false** in that generality; this file contains the counterexamples.  They are the reason why
the three `Prop`s now carry the hypotheses `NeverBot φ` and `LowerSemicontinuous φ` (the
standing assumptions of \cite{MuS20}).

* `old_msCor312_false`: for `φ ≡ -∞` on `ℝ`, `φ` is `1`-convex in the sense of `MSConvex` and
  the constant curve is an `EVI_0` solution, but not an `EVI_1` solution.  So
  \cite[Cor. 3.12]{MuS20} fails without `φ > -∞`.
* `old_msThm310_false`: on `ℂ`, let `φ(z) = -Im z` for `z ≠ 0` and `φ(0) = 5` (not lower
  semicontinuous at `0`).  Then `S_t z = z + i t` is an `EVI_0` flow in the closed upper
  half-plane `D`, the segment from `-1` to `1` is a geodesic contained in `D`, and the
  inequality `prelim:eq-convex` fails at its midpoint.  So \cite[Thm. 3.10(4)]{MuS20} fails
  without lower semicontinuity.
* `old_msErrorEstimate_false`: the statement of `MSErrorEstimate` without its two hypotheses
  on `φ` is false for `φ ≡ -∞` on `ℝ` (every sequence is an exact scheme of `φ ≡ -∞`).
-/

@[expose] public section

namespace EVIPaper.Sec5.MSCounterexamples

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec3

/-! ### `φ ≡ -∞` on `ℝ` -/

/-- The functional `φ ≡ -∞` on `ℝ`. -/
noncomputable def phiBot : ℝ → EReal := fun _ => ⊥

theorem dom_phiBot (x : ℝ) : x ∈ dom phiBot := by
  show (⊥ : EReal) < ⊤
  exact bot_lt_top

/-- Constant curves are `EVI_0` solutions of `φ ≡ -∞` (in the integral formulation the
functional acts as the zero functional). -/
theorem isEVISolution_const (x : ℝ) : IsEVISolution phiBot 0 (fun _ : ℝ => x) := by
  refine ⟨fun _ _ => dom_phiBot _, continuousOn_const, fun _ _ _ _ => ?_, ?_, Subset.rfl⟩
  · simp [phiBot]
  · intro w _ s t _ hst
    unfold EVIInequality
    simp [phiBot]

/-- `φ ≡ -∞` is `λ`-convex in the sense of \cite{MuS20}, for every `λ`. -/
theorem msConvex_phiBot (lam : ℝ) : MSConvex phiBot lam :=
  fun x _ y _ => ⟨seg x y, ⟨isGeodesic_seg x y, seg_zero x y, seg_one x y⟩,
    fun _ _ _ _ => bot_le⟩

/-- **\cite[Cor. 3.12]{MuS20} fails without `φ > -∞`**: the statement of `MSCor312` without
its two hypotheses on `φ` is false for `φ ≡ -∞` on `ℝ`. -/
theorem old_msCor312_false :
    ¬ (∀ lam₁ lam₂ : ℝ, lam₁ < lam₂ → MSConvex phiBot lam₂ → ∀ u : ℝ → ℝ,
      IsEVISolution phiBot lam₁ u → IsEVISolution phiBot lam₂ u) := by
  intro h
  have h1 := h 0 1 one_pos (msConvex_phiBot 1) _ (isEVISolution_const 0)
  have h2 := h1.evi 1 (dom_phiBot 1) 1 2 one_pos (by norm_num)
  unfold EVIInequality at h2
  simp [phiBot] at h2
  norm_num at h2

/-- **\cite[Thm. 5.9]{MuS20} fails for a functional with the value `-∞`**: the statement of
`MSErrorEstimate` without its two hypotheses on `φ` is false for `φ ≡ -∞` on `ℝ`.  Every
sequence is an exact scheme, the identity is an `EVI_0` flow, and the right-hand side of the
estimate vanishes for `u₀ = U⁰`. -/
theorem old_msErrorEstimate_false :
    ¬ (GeodesicSpace ℝ → (0 : ℝ) ≤ 0 → WeaklyGeodesicallyConvex phiBot 0 → ∀ S : ℝ → ℝ → ℝ,
      IsEVIFlow phiBot 0 (closure (dom phiBot)) S → ∀ (τ : ℝ) (U : ℕ → ℝ), 0 < τ → τ < 1 →
        -12 * (0 : ℝ) * τ ≤ 1 → IsMMScheme phiBot τ U → ∀ u₀ ∈ closure (dom phiBot),
          ∀ t : ℝ, 0 ≤ t →
            dist (S t u₀) (piecewiseConstant τ U t) ≤ Real.exp (-(0 : ℝ) * t) * dist u₀ (U 0)
              + 10 * (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) ^ (1 / 4 : ℝ)
                * Real.exp (-6 * (0 : ℝ) * ((⌈t / τ⌉₊ : ℝ) * τ))
                * Real.sqrt ((phiBot (U 0)).toReal - (moreauYosida phiBot
                    (∫ r in (0 : ℝ)..3 * Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)),
                      Real.exp ((0 : ℝ) * r)) (U 0)).toReal)) := by
  intro h
  have geo : GeodesicSpace ℝ :=
    ⟨fun x y => ⟨seg x y, isGeodesic_seg x y, seg_zero x y, seg_one x y⟩⟩
  have hweak : WeaklyGeodesicallyConvex phiBot 0 :=
    fun x _ y _ => ⟨seg x y, ⟨isGeodesic_seg x y, seg_zero x y, seg_one x y⟩,
      fun _ _ _ _ _ _ _ _ => bot_le⟩
  have hflow : IsEVIFlow phiBot 0 (closure (dom phiBot)) (fun _ x => x) :=
    ⟨fun _ _ _ hx => hx, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => continuousOn_id,
      fun x _ => isEVISolution_const x, fun _ _ => tendsto_const_nhds⟩
  have hscheme : IsMMScheme phiBot (1 / 2) (fun n : ℕ => (n : ℝ)) :=
    ⟨dom_phiBot _, fun n W => by simp [mmFunctional, phiBot]⟩
  have hmem : (0 : ℝ) ∈ closure (dom phiBot) := subset_closure (dom_phiBot 0)
  have key := h geo le_rfl hweak _ hflow (1 / 2) (fun n : ℕ => (n : ℝ)) (by norm_num)
    (by norm_num) (by norm_num) hscheme 0 hmem 1 (by norm_num)
  have hc : ⌈(1 : ℝ) / (1 / 2)⌉₊ = 2 := by
    rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num]
    exact Nat.ceil_natCast 2
  have hmy : ∀ σ : ℝ, (moreauYosida phiBot σ ((fun n : ℕ => (n : ℝ)) 0)).toReal = 0 := by
    intro σ
    simp [moreauYosida, mmFunctional, phiBot]
  unfold piecewiseConstant at key
  rw [hc, hmy] at key
  simp [phiBot] at key
  norm_num at key

/-! ### A functional on `ℂ` that is not lower semicontinuous -/

/-- `ψ(z) = -Im z` for `z ≠ 0`, `ψ(0) = 5`. -/
noncomputable def psiC (z : ℂ) : ℝ := if z = 0 then 5 else -z.im

/-- The functional `φ = ψ` on `ℂ`, with values in `ℝ ⊂ (-∞, +∞]`. -/
noncomputable def phiC : ℂ → EReal := fun z => ((psiC z : ℝ) : EReal)

theorem phiC_toReal (z : ℂ) : (phiC z).toReal = psiC z := EReal.toReal_coe _

theorem neverBot_phiC : NeverBot phiC := fun _ => EReal.coe_ne_bot _

theorem dom_phiC (z : ℂ) : z ∈ dom phiC := EReal.coe_lt_top _

theorem psiC_ge (w : ℂ) : -w.im ≤ psiC w := by
  unfold psiC
  split_ifs with h
  · rw [h]
    norm_num
  · exact le_rfl

theorem psiC_of_im_pos {z : ℂ} (h : 0 < z.im) : psiC z = -z.im := by
  have h0 : z ≠ 0 := by
    rintro rfl
    simp at h
  simp [psiC, h0]

/-- The squared distance from a point of the vertical line through `z`. -/
theorem dist_sq_vertical (z w : ℂ) (r : ℝ) :
    dist (z + r * Complex.I) w ^ 2 = (z.re - w.re) ^ 2 + (z.im + r - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- Vertical translation is an `EVI_0` solution of `φ` from every point of the closed upper
half-plane. -/
theorem isEVISolution_vertical {z : ℂ} (hz : 0 ≤ z.im) :
    IsEVISolution phiC 0 (fun r : ℝ => z + r * Complex.I) := by
  have hval : ∀ r : ℝ, 0 < r → (phiC (z + r * Complex.I)).toReal = -z.im - 1 * r := by
    intro r hr
    rw [phiC_toReal, psiC_of_im_pos (by simp; linarith)]
    simp
    ring
  refine ⟨fun _ _ => dom_phiC _, Continuous.continuousOn (by fun_prop), ?_, ?_, Subset.rfl⟩
  · intro s t hs hst
    refine (intervalIntegrable_congr ?_).1
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun r : ℝ => -z.im - 1 * r) s t)
    intro r hr
    rw [uIoc_of_le hst] at hr
    exact (hval r (hs.trans hr.1)).symm
  · intro w _ s t hs hst
    unfold EVIInequality
    have e : ∫ r in s..t, ((phiC (z + r * Complex.I)).toReal
        + 0 / 2 * dist (z + r * Complex.I) w ^ 2) = ∫ r in s..t, (-z.im - 1 * r) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hst.le] at hr
      show (phiC (z + r * Complex.I)).toReal + 0 / 2 * dist (z + r * Complex.I) w ^ 2
        = -z.im - 1 * r
      rw [hval r (lt_of_lt_of_le hs hr.1)]
      ring
    rw [e, integral_affine, dist_sq_vertical, dist_sq_vertical, phiC_toReal]
    have h1 := mul_le_mul_of_nonneg_left (psiC_ge w) (by linarith : (0 : ℝ) ≤ t - s)
    nlinarith

/-- Vertical translation is an `EVI_0` flow of `φ` in the closed upper half-plane. -/
theorem isEVIFlow_vertical :
    IsEVIFlow phiC 0 {z : ℂ | 0 ≤ z.im} (fun t z => z + t * Complex.I) := by
  refine ⟨?_, ?_, ?_, ?_, fun z hz => isEVISolution_vertical hz, ?_⟩
  · intro t ht z hz
    show 0 ≤ (z + t * Complex.I).im
    have hz' : 0 ≤ z.im := hz
    simp
    linarith
  · intro z _
    simp
  · intro s t _ _ z _
    push_cast
    ring
  · intro t _
    exact Continuous.continuousOn (by fun_prop)
  · intro z _
    show Tendsto (fun t : ℝ => z + t * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 z)
    have hc : Continuous fun t : ℝ => z + t * Complex.I := by fun_prop
    have h1 := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
    exact tendsto_nhdsWithin_of_tendsto_nhds h1

/-- **\cite[Thm. 3.10(4)]{MuS20} fails without lower semicontinuity**: the statement of
`MSThm310` without its two hypotheses on `φ` is false for `φ = phiC` on `ℂ`, a functional
with values in `ℝ` that is not lower semicontinuous at `0`. -/
theorem old_msThm310_false :
    ¬ (∀ (D : Set ℂ) (S : ℝ → ℂ → ℂ), D ⊆ closure (dom phiC) → IsEVIFlow phiC 0 D S →
      ∀ γ : ℝ → ℂ, IsGeodesic γ → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) →
        EndpointInequality phiC 0 γ) := by
  intro h
  have hsub : {z : ℂ | 0 ≤ z.im} ⊆ closure (dom phiC) := fun z _ => subset_closure (dom_phiC z)
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, seg (-1 : ℂ) 1 t ∈ {z : ℂ | 0 ≤ z.im} := by
    intro t _
    show 0 ≤ (seg (-1 : ℂ) 1 t).im
    simp [seg]
  have key := h _ _ hsub isEVIFlow_vertical (seg (-1 : ℂ) 1) (isGeodesic_seg _ _) hin
    (dom_phiC _) (dom_phiC _) (1 / 2) ⟨by norm_num, by norm_num⟩
  have hmid : seg (-1 : ℂ) 1 (1 / 2) = 0 := by
    simp [seg]
    norm_num
  rw [hmid, seg_zero, seg_one, phiC_toReal, phiC_toReal] at key
  have h0 : psiC 0 = 5 := by simp [psiC]
  have h1 : psiC (-1) = 0 := by simp [psiC]
  have h2 : psiC 1 = 0 := by simp [psiC]
  unfold phiC at key
  rw [h0, h1, h2, EReal.coe_le_coe_iff] at key
  norm_num at key

end EVIPaper.Sec5.MSCounterexamples
