module

public import CurvatureSign.Rates.GirthBadCell

/-!
# Error between the first and last bad cells of a block

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped ENNReal

variable {Γ : Type*} [MetricSpace Γ] {φ : PhysicalCone Γ → EReal} {ell h M : ℝ}
  {U : ℕ → PhysicalCone Γ} {u : ℝ → PhysicalCone Γ}

private theorem first_last_bad {good : ℕ → Prop} {i k : ℕ}
    (hbad : ¬ ∀ j, i ≤ j → j < k → good j) :
    ∃ f l, i ≤ f ∧ f ≤ l ∧ l < k ∧ ¬ good f ∧ ¬ good l ∧
      (∀ j, i ≤ j → j < f → good j) ∧ (∀ j, l+1 ≤ j → j < k → good j) := by
  classical
  let S := (Finset.Ico i k).filter (fun j ↦ ¬good j)
  push Not at hbad
  obtain ⟨b, hib, hbk, hbg⟩ := hbad
  have hS : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hib,hbk⟩,hbg⟩⟩
  have hf := Finset.mem_filter.mp (S.min'_mem hS)
  have hl := Finset.mem_filter.mp (S.max'_mem hS)
  refine ⟨S.min' hS, S.max' hS, (Finset.mem_Ico.mp hf.1).1, S.min'_le _ (S.max'_mem hS),
    (Finset.mem_Ico.mp hl.1).2, hf.2, hl.2, ?_, ?_⟩
  · intro j hij hjf
    by_contra hn
    have hjk := hjf.trans (Finset.mem_Ico.mp hf.1).2
    exact hjf.not_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hij,hjk⟩,hn⟩))
  · intro j hlj hjk
    by_contra hn
    have hij := (Finset.mem_Ico.mp hl.1).1.trans (Nat.le_of_succ_le hlj)
    exact (Nat.not_lt_of_ge (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hij,hjk⟩,hn⟩))) hlj

/-- Node error on an arbitrary block. At zero curvature the bound is
independent of its duration. For positive ell the short-block constants
come from the first bad entrance and the last bad exit. -/
theorem ArclengthGraph.rate_block_nodes (G : ArclengthGraph Γ) (hg : ENNReal.ofReal π < linkGirth Γ)
    (P : ExactFlowComparison φ ell h U u) {N i k : ℕ} (H : GridSpeedBounds φ h M U u N)
    (hik : i ≤ k) (hkN : k ≤ N) :
    (ell = 0 → gridFlowError h U u k ≤ 48*gridFlowError h U u i + 315*M*h) ∧
    (ell*(((k : ℝ)-(i : ℝ))*h) ≤ 1/10000 →
      gridFlowError h U u k ≤ 384*gridFlowError h U u i + 1646*M*h) := by
  let d := gridFlowError h U u
  have hi0 : 0 ≤ d i := dist_nonneg
  have hQ := mul_nonneg H.nonneg P.step_pos.le
  by_cases hall : ∀ j, i ≤ j → j < k → GoodCell φ ell h U u j
  · obtain ⟨h0,h1⟩ := P.good_run_nodes H hik hkN hall
    exact ⟨fun hz ↦ by linarith only [h0 hz, hi0, hQ], fun hs ↦ by linarith only [h1 hs,hi0,hQ]⟩
  obtain ⟨f,l,hif,hfl,hlk,hf,hl,hpre,hpost⟩ := first_last_bad hall
  have hfront := P.good_run_nodes H hif (by omega : f ≤ N) hpre
  have htail := P.good_run_nodes H hlk hkN hpost
  have hentry := G.bad_entry_radii hg P H (by omega : f < N) hf
  have hshort {a b : ℕ} (hia : i ≤ a) (hbk : b ≤ k) :
      ell*(((b : ℝ)-(a : ℝ))*h) ≤ ell*(((k : ℝ)-(i : ℝ))*h) := by
    have he := P.ell_nonneg
    have hh := P.step_pos.le
    gcongr
  constructor
  · intro hz
    have hstart : max ((U f).radius) ((u ((f : ℝ)*h)).radius) ≤ 2*d i + 13*M*h := by
      linarith only [hentry, hfront.1 hz, hQ]
    have hend := (G.bad_cell_end hg P H hfl (by omega : l < N) hstart hl).1 hz
    have hmax : max (24*(2*d i+13*M*h)+2*M*h) (2*(2*d i+13*M*h)+4*M*h) ≤ 48*d i+314*M*h :=
      max_le (by ring_nf; exact le_rfl) (by linarith only [hi0,hQ])
    linarith only [hend.trans hmax, htail.1 hz]
  · intro hs
    have hstart : max ((U f).radius) ((u ((f : ℝ)*h)).radius) ≤ 4*d i+17*M*h := by
      linarith only [hentry, hfront.2 ((hshort le_rfl (by omega : f ≤ k)).trans hs), hQ]
    have hend := (G.bad_cell_end hg P H hfl (by omega : l < N) hstart hl).2
      ((hshort hif hlk.le).trans hs)
    have hgood := htail.2 ((hshort (by omega : i ≤ l+1) le_rfl).trans hs)
    linarith only [hend,hgood]

end CurvatureSign.GraphCone
