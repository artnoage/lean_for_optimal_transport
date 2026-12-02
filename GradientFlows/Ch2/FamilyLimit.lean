module

/- Written by codex. -/

public import GradientFlows.Ch2.SolutionLimit

/-!
# Selection from a family of minimizing-movement partitions

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Corollary 3.3.4, pp. 70–71.
A family containing arbitrarily fine partitions supplies a strictly decreasing sequence
of subcritical meshes. Each selected partition starts from its prescribed initial datum.
-/

@[expose] public section

namespace GradientFlows

open Filter Set Topology EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

/-- **AGS Corollary 3.3.4, family form.** Under Assumptions 2.1a–c and (3.3.7), choose
partitions, discrete solutions and normalized variational interpolants realizing a common
limit. The initial datum of the limiting curve has finite energy. -/
theorem discreteSolution_limit_of_family {σ : TopologicalSpace X} (hσ : IsCompatibleTopology σ)
    {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p)
    (hc : SeqCompactBoundedSublevels σ φ) {Λ : Set Partition} (hΛ : Λ.Nonempty)
    (hmesh : sInf (Partition.mesh '' Λ) = 0) {z : Partition → X} {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hinit : ∀ (P : ℕ → Partition), (∀ n, P n ∈ Λ) →
      Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0) → Tendsto (fun n ↦ z (P n)) atTop (@nhds X σ u₀))
    (henergy : ∀ (P : ℕ → Partition), (∀ n, P n ∈ Λ) →
      Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0) → Tendsto (fun n ↦ φ (z (P n))) atTop (𝓝 (φ u₀)))
    (hd : ∃ D : ℝ, ∀ P ∈ Λ, dist (z P) u₀ ≤ D) :
    ∃ P : ℕ → Partition, (∀ n, P n ∈ Λ) ∧ StrictAnti (fun n ↦ (P n).mesh) ∧
      Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0) ∧
      ∃ (U : ℕ → ℕ → X) (V : ℕ → ℝ → X) (u : ℝ → X) (e A : ℝ → ℝ),
        (∀ n, U n 0 = z (P n)) ∧ (∀ n, IsDiscreteSolution φ p (P n) (U n)) ∧
        (∀ n, IsDeGiorgiInterp φ p (P n) (U n) (V n) ∧ V n 0 = U n 0) ∧
        DiscreteSolutionLimit σ φ p P U V u₀ u e A := by
  obtain ⟨τs, us, m, _, hs⟩ := exists_deGiorgiSetting_of_lt_tauStar (δ := 0)
    hσ hls hc hp le_rfl (by simpa only [ENNReal.ofReal_zero] using hco.tauStar_pos)
  obtain ⟨P, hP, hdec, hlim⟩ := Partition.exists_seq_mesh_strictAnti_lt hΛ hmesh hs.pos
  have hτ : ENNReal.ofReal τs ≤ tauStar φ p :=
    le_iSup_of_le τs <| le_iSup_of_le hs.pos <| le_iSup_of_le ⟨us, hs.bot_lt⟩ le_rfl
  have hsmall (n) : ENNReal.ofReal (P n).mesh < tauStar φ p :=
    ((ENNReal.ofReal_lt_ofReal_iff hs.pos).mpr (hP n).2).trans_le hτ
  choose U hU0 hU using fun n ↦ exists_isDiscreteSolution hσ hls hc hp (P n) (hsmall n) (z (P n))
  choose V hV hV0 using fun n ↦ hs.exists_deGiorgiInterp (P n) (U n) (hP n).2
  have hz : Tendsto (fun n ↦ U n 0) atTop (@nhds X σ u₀) := by
    simpa only [hU0] using hinit P (fun n ↦ (hP n).1) hlim
  have he : Tendsto (fun n ↦ φ (U n 0)) atTop (𝓝 (φ u₀)) := by
    simpa only [hU0] using henergy P (fun n ↦ (hP n).1) hlim
  obtain ⟨D, hD⟩ := hd
  have hb (n) : dist (U n 0) u₀ ≤ D := by simpa only [hU0] using hD (P n) (hP n).1
  obtain ⟨k, u, e, A, hk, hresult⟩ := discreteSolution_limit hσ hp hls hco hc hu₀ hlim hU hV hV0
    hz he ⟨D, .of_forall hb⟩
  exact ⟨P ∘ k, fun n ↦ (hP (k n)).1, hdec.comp_strictMono hk, hlim.comp hk.tendsto_atTop,
    U ∘ k, V ∘ k, u, e, A, fun n ↦ hU0 (k n), fun n ↦ hU (k n),
    fun n ↦ ⟨hV (k n), hV0 (k n)⟩, hresult⟩

end GradientFlows
