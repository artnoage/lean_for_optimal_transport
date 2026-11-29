/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic

/-! Author: codex. The normalized polar angle of a two-radius cone chord at angle zero. -/

namespace G1ConeAngle

open Filter Topology

/-- The point a + b exp(iθ) on the chord, with a=(1−t)r₀ and b=tr₁. -/
noncomputable def chord (a b θ : ℝ) : ℂ :=
  ⟨a + b * Real.cos θ, b * Real.sin θ⟩

private theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero hx]
  field_simp

/-- The removable singularity is computed directly from the imaginary part of the chord. -/
theorem angle_div_factorization (a b θ : ℝ) (hθ : θ ≠ 0)
    (hd : ‖chord a b θ‖ * Real.sinc (chord a b θ).arg ≠ 0) :
    (chord a b θ).arg / θ =
      b * Real.sinc θ / (‖chord a b θ‖ * Real.sinc (chord a b θ).arg) := by
  apply (div_eq_div_iff hθ hd).mpr
  calc
    _ = ‖chord a b θ‖ * ((chord a b θ).arg * Real.sinc (chord a b θ).arg) := by ring
    _ = (chord a b θ).im := by rw [mul_sinc, Complex.norm_mul_sin_arg]
    _ = b * (θ * Real.sinc θ) := by rw [mul_sinc]; rfl
    _ = b * Real.sinc θ * θ := by ring

/-- Joint limit, including varying times and endpoint radii, and times tending to either
endpoint. Only the limiting real part of the chord needs to be positive. -/
theorem angle_div_tendsto {ι : Type*} {l : Filter ι} {a b θ : ι → ℝ} {A B : ℝ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hθ : Tendsto θ l (𝓝 0))
    (hθne : ∀ᶠ i in l, θ i ≠ 0) (hs : 0 < A + B) :
    Tendsto (fun i ↦ (chord (a i) (b i) (θ i)).arg / θ i) l (𝓝 (B / (A + B))) := by
  let z (i : ι) := chord (a i) (b i) (θ i)
  have hre : Tendsto (fun i ↦ a i + b i * Real.cos (θ i)) l (𝓝 (A + B)) := by
    simpa using ha.add (hb.mul (Real.continuous_cos.tendsto 0 |>.comp hθ))
  have him : Tendsto (fun i ↦ b i * Real.sin (θ i)) l (𝓝 0) := by
    simpa using hb.mul (Real.continuous_sin.tendsto 0 |>.comp hθ)
  have hz : Tendsto z l (𝓝 ((A + B : ℝ) : ℂ)) := by
    exact (Complex.equivRealProdCLM.symm.continuous.tendsto (A + B, 0)).comp (hre.prodMk_nhds him)
  have harg : Tendsto (fun i ↦ (z i).arg) l (𝓝 0) := by
    simpa only [Function.comp_def, Complex.arg_ofReal_of_nonneg hs.le] using
      (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.mpr hs)).tendsto.comp hz
  have hn : Tendsto (fun i ↦ ‖z i‖) l (𝓝 (A + B)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] using hz.norm
  have hd : Tendsto (fun i ↦ ‖z i‖ * Real.sinc (z i).arg) l (𝓝 (A + B)) := by
    simpa using hn.mul ((Real.continuous_sinc.tendsto 0).comp harg)
  have hnum : Tendsto (fun i ↦ b i * Real.sinc (θ i)) l (𝓝 B) := by
    simpa using hb.mul ((Real.continuous_sinc.tendsto 0).comp hθ)
  apply (hnum.div hd hs.ne').congr'
  filter_upwards [hθne, hd.eventually (eventually_ne_nhds hs.ne')] with i hi hdi
  exact (angle_div_factorization _ _ _ hi hdi).symm

#print axioms angle_div_factorization
#print axioms angle_div_tendsto

end G1ConeAngle
