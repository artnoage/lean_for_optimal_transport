module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.ClosedDomainSobolev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-! The homogeneous domain Sobolev inequality on Euclidean space and on closed half-spaces.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace Convolution
open DomainSobolev

/-! ## The Loomis–Whitney inequality and estimates along coordinate lines -/

section LoomisWhitneyEngine

private theorem ennreal_finset_prod_rpow {ι : Type*} (S : Finset ι) (g : ι → ℝ≥0∞)
    {p : ℝ} (hp : 0 ≤ p) :
    (∏ i ∈ S, g i) ^ p = ∏ i ∈ S, g i ^ p := by
  classical
  induction S using Finset.induction with
  | empty => simp [ENNReal.one_rpow]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hp, ih, Finset.prod_insert ha]

/-- Generalized Hölder's inequality in `ℝ≥0∞` for `|S|` measurable factors each raised to `1 / |S|`. -/
private theorem lintegral_prod_rpow_inv_card_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset ι) (hS : S.Nonempty)
    (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ S, Measurable (f i)) :
    ∫⁻ x, (∏ i ∈ S, f i x ^ (1 / (S.card : ℝ))) ∂μ ≤
      ∏ i ∈ S, (∫⁻ x, f i x ∂μ) ^ (1 / (S.card : ℝ)) := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hm : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
      have hm1 : (0 : ℝ) < (s.card : ℝ) + 1 := by linarith
      have hcard : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      rw [hcard]
      let p : ℝ := (s.card : ℝ) + 1
      let q : ℝ := ((s.card : ℝ) + 1) / (s.card : ℝ)
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨by linarith, ?_⟩
        dsimp [p, q]; field_simp [hm.ne', hm1.ne']; ring
      let H : α → ℝ≥0∞ := fun x ↦ ∏ i ∈ s, f i x ^ (1 / (s.card : ℝ))
      have hH_meas : Measurable H :=
        Finset.measurable_prod s fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).pow_const _
      have hprod_eq : ∀ x,
          (∏ i ∈ insert a s, f i x ^ (1 / p)) = f a x ^ (1 / p) * H x ^ (1 / q) := by
        intro x
        rw [Finset.prod_insert ha]
        congr 1
        dsimp [H, p, q]
        rw [ennreal_finset_prod_rpow s _ (by positivity)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp [hm.ne', hm1.ne']
      calc ∫⁻ x, (∏ i ∈ insert a s, f i x ^ (1 / p)) ∂μ
          = ∫⁻ x, (f a x ^ (1 / p)) * (H x ^ (1 / q)) ∂μ := lintegral_congr hprod_eq
        _ ≤ (∫⁻ x, (f a x ^ (1 / p)) ^ p ∂μ) ^ (1 / p) *
              (∫⁻ x, (H x ^ (1 / q)) ^ q ∂μ) ^ (1 / q) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
              ((hf a (Finset.mem_insert_self a s)).pow_const _).aemeasurable
              (hH_meas.pow_const _).aemeasurable
        _ = (∫⁻ x, f a x ∂μ) ^ (1 / p) * (∫⁻ x, H x ∂μ) ^ (1 / q) := by
            have h1 : ∀ x, (f a x ^ (1 / p)) ^ p = f a x := fun x ↦ by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hm1.ne', ENNReal.rpow_one]
            have hq0 : q ≠ 0 := by dsimp [q]; positivity
            have h2 : ∀ x, (H x ^ (1 / q)) ^ q = H x := fun x ↦ by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0, ENNReal.rpow_one]
            simp_rw [h1, h2]
        _ ≤ (∫⁻ x, f a x ∂μ) ^ (1 / p) *
              (∏ i ∈ s, (∫⁻ x, f i x ∂μ) ^ (1 / (s.card : ℝ))) ^ (1 / q) := by
            gcongr
            exact ih hs (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        _ = ∏ i ∈ insert a s, (∫⁻ x, f i x ∂μ) ^ (1 / p) := by
            rw [Finset.prod_insert ha]
            congr 1
            rw [ennreal_finset_prod_rpow s _ (by dsimp [q]; positivity)]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← ENNReal.rpow_mul]
            congr 1
            dsimp [p, q]
            field_simp [hm.ne', hm1.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

/-- Replace the first `m` coordinates of `x : Fin d → ℝ` by `z : Fin m → ℝ`. -/
private def pastePrefix {d : ℕ} (m : ℕ) (_hm : m ≤ d)
    (z : Fin m → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ if hj : j.val < m then z ⟨j.val, hj⟩ else x j

private theorem measurable_pastePrefix {d m : ℕ} (hm : m ≤ d) :
    Measurable (fun p : (Fin m → ℝ) × (Fin d → ℝ) ↦ pastePrefix m hm p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  dsimp [pastePrefix]
  split_ifs with hj
  · exact (measurable_pi_apply (⟨j.val, hj⟩ : Fin m)).comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

/-- Iterated 1D Lebesgue integral over the first `m` coordinates of `Fin d → ℝ`. -/
private noncomputable def intPrefix {d : ℕ} :
    ∀ (m : ℕ), m ≤ d → ((Fin d → ℝ) → ℝ≥0∞) → (Fin d → ℝ) → ℝ≥0∞
  | 0, _, Φ, x => Φ x
  | m + 1, hm, Φ, x =>
      ∫⁻ t : ℝ, intPrefix m (Nat.le_of_succ_le hm) Φ (Function.update x ⟨m, hm⟩ t) ∂volume

private theorem measurable_intPrefix {d : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ d) {Φ : (Fin d → ℝ) → ℝ≥0∞},
      Measurable Φ → Measurable (intPrefix m hm Φ)
  | 0, _, _, hΦ => hΦ
  | m + 1, hm, Φ, hΦ => by
    have hrec := measurable_intPrefix m (Nat.le_of_succ_le hm) hΦ
    have hupd : Measurable (fun p : (Fin d → ℝ) × ℝ ↦ Function.update p.1 ⟨m, hm⟩ p.2) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hj : j = ⟨m, hm⟩
      · subst hj; simpa using measurable_snd
      · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
    exact (hrec.comp hupd).lintegral_prod_right'

private theorem intPrefix_mono {d : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ d) {Φ Ψ : (Fin d → ℝ) → ℝ≥0∞},
      (∀ x, Φ x ≤ Ψ x) → ∀ x, intPrefix m hm Φ x ≤ intPrefix m hm Ψ x
  | 0, _, _, _, h, x => h x
  | m + 1, hm, _, _, h, x =>
      lintegral_mono fun t ↦ intPrefix_mono m (Nat.le_of_succ_le hm) h (Function.update x ⟨m, hm⟩ t)

private theorem intPrefix_eq_lintegral_pastePrefix {d : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ d) {Φ : (Fin d → ℝ) → ℝ≥0∞}, Measurable Φ → ∀ x : Fin d → ℝ,
      intPrefix m hm Φ x = ∫⁻ z : Fin m → ℝ, Φ (pastePrefix m hm z x) ∂volume
  | 0, hm, Φ, _, x => by
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun a : Fin 0 ↦ isEmptyElim a) := by
      rw [MeasureTheory.volume_pi, Measure.pi_of_empty]
    rw [hvol, lintegral_dirac]
    simp only [intPrefix]
    exact congrArg Φ (funext fun j ↦ by simp [pastePrefix])
  | m + 1, hm, Φ, hΦ, x => by
    simp only [intPrefix]
    have hrec : ∀ t : ℝ,
        intPrefix m (Nat.le_of_succ_le hm) Φ (Function.update x ⟨m, hm⟩ t) =
          ∫⁻ z : Fin m → ℝ, Φ (pastePrefix m (Nat.le_of_succ_le hm) z (Function.update x ⟨m, hm⟩ t)) ∂volume :=
      fun t ↦ intPrefix_eq_lintegral_pastePrefix m (Nat.le_of_succ_le hm) hΦ _
    simp_rw [hrec]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
    have hemp : MeasurePreserving e (volume.prod volume) (volume : Measure (Fin (m + 1) → ℝ)) :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
    have hpaste : ∀ p : ℝ × (Fin m → ℝ),
        pastePrefix m (Nat.le_of_succ_le hm) p.2 (Function.update x ⟨m, hm⟩ p.1) =
          pastePrefix (m + 1) hm (e p) x := by
      rintro ⟨t, z⟩
      funext j
      dsimp [pastePrefix, e]
      by_cases hjm : j.val < m
      · have hjm1 : j.val < m + 1 := Nat.lt_succ_of_lt hjm
        rw [dite_eq_left hjm, dite_eq_left hjm1]
        have hlt : (⟨j.val, hjm1⟩ : Fin (m + 1)) = (Fin.last m).succAbove ⟨j.val, hjm⟩ := by
          ext; simp [Fin.succAbove_last_apply]
        change z ⟨j.val, hjm⟩ = (Fin.last m).insertNth (α := fun _ ↦ ℝ) t z ⟨j.val, hjm1⟩
        rw [hlt, Fin.insertNth_apply_succAbove]
      · by_cases hjeq : j.val = m
        · have hjm1 : j.val < m + 1 := by omega
          rw [dite_eq_right hjm, dite_eq_left hjm1]
          have hupd : Function.update x ⟨m, hm⟩ t j = t := by
            have hjeq' : j = ⟨m, hm⟩ := Fin.ext hjeq
            rw [hjeq', Function.update_self]
          have hlast : (⟨j.val, hjm1⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hjeq
          rw [hupd, hlast]
          change t = (Fin.last m).insertNth (α := fun _ ↦ ℝ) t z (Fin.last m)
          rw [Fin.insertNth_apply_same]
        · have hjm1 : ¬ j.val < m + 1 := by omega
          have hjne : j ≠ ⟨m, hm⟩ := fun h ↦ hjeq (congrArg Fin.val h)
          rw [dite_eq_right hjm, dite_eq_right hjm1, Function.update_of_ne hjne]
    have hmeas_prod : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ Φ (pastePrefix (m + 1) hm (e p) x)) :=
      hΦ.comp ((measurable_pastePrefix hm).comp (e.measurable.prodMk measurable_const))
    calc (∫⁻ t : ℝ, ∫⁻ z : Fin m → ℝ,
            Φ (pastePrefix m (Nat.le_of_succ_le hm) z (Function.update x ⟨m, hm⟩ t)) ∂volume ∂volume)
        = ∫⁻ t : ℝ, ∫⁻ z : Fin m → ℝ, Φ (pastePrefix (m + 1) hm (e (t, z)) x) ∂volume ∂volume :=
            lintegral_congr fun t ↦ lintegral_congr fun z ↦ by rw [hpaste (t, z)]
      _ = ∫⁻ p : ℝ × (Fin m → ℝ), Φ (pastePrefix (m + 1) hm (e p) x) ∂(volume.prod volume) :=
            (lintegral_prod _ hmeas_prod.aemeasurable).symm
      _ = ∫⁻ z : Fin (m + 1) → ℝ, Φ (pastePrefix (m + 1) hm z x) ∂volume :=
            (hemp.lintegral_comp (f := fun z ↦ Φ (pastePrefix (m + 1) hm z x))
              (hΦ.comp ((measurable_pastePrefix hm).comp (measurable_id.prodMk measurable_const))))

private theorem intPrefix_full_eq_lintegral {d : ℕ} {Φ : (Fin d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ)
    (x : Fin d → ℝ) :
    intPrefix d le_rfl Φ x = ∫⁻ z : Fin d → ℝ, Φ z ∂volume := by
  rw [intPrefix_eq_lintegral_pastePrefix d le_rfl hΦ x]
  refine lintegral_congr fun z ↦ congrArg Φ ?_
  funext j
  simp [pastePrefix, j.isLt]

/-- Partial integral auxiliary for the Loomis–Whitney induction: integrates `F i` over all
coordinates `< k` other than `i`. -/
private noncomputable def lwPartial {d : ℕ} (F : Fin d → (Fin d → ℝ) → ℝ≥0∞) :
    ∀ (k : ℕ), k ≤ d → Fin d → (Fin d → ℝ) → ℝ≥0∞
  | 0, _, i, x => F i x
  | k + 1, hk, i, x =>
      if i.val = k then lwPartial F k (Nat.le_of_succ_le hk) i x
      else ∫⁻ t : ℝ, lwPartial F k (Nat.le_of_succ_le hk) i (Function.update x ⟨k, hk⟩ t) ∂volume

/-- **Loomis–Whitney / Gagliardo–Nirenberg–Sobolev inequality in `ℝ≥0∞` (`d ≥ 2`).**
If a measurable `U : (Fin d → ℝ) → ℝ≥0∞` is bounded along every coordinate line `i` by the
1D integral of `H i`, then `‖U‖_{L^{d/(d-1)}} ≤ ∏ i, (∫⁻ H i)^{1/d}`. -/
theorem loomis_whitney_gns_ennreal {d : ℕ} (hd : 2 ≤ d)
    {U : (Fin d → ℝ) → ℝ≥0∞} (_hU_meas : Measurable U)
    {H : Fin d → (Fin d → ℝ) → ℝ≥0∞} (hH_meas : ∀ i, Measurable (H i))
    (hline : ∀ i : Fin d, ∀ x : Fin d → ℝ, U x ≤ ∫⁻ t : ℝ, H i (Function.update x i t) ∂volume) :
    (∫⁻ x, U x ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
      ∏ i : Fin d, (∫⁻ x, H i x ∂volume) ^ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let F : Fin d → (Fin d → ℝ) → ℝ≥0∞ := fun i x ↦ ∫⁻ t : ℝ, H i (Function.update x i t) ∂volume
  have hF_meas : ∀ i, Measurable (F i) := fun i ↦ by
    have hupd : Measurable (fun p : (Fin d → ℝ) × ℝ ↦ Function.update p.1 i p.2) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; simpa using measurable_snd
      · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
    exact ((hH_meas i).comp hupd).lintegral_prod_right'
  have hF_indep : ∀ i x t, F i (Function.update x i t) = F i x := fun i x t ↦ by
    dsimp [F]; refine lintegral_congr fun s ↦ by rw [Function.update_idem]
  have hG_meas : ∀ (k : ℕ) (hk : k ≤ d) (i : Fin d), Measurable (lwPartial F k hk i) := by
    intro k
    induction k with
    | zero => intro _ i; exact hF_meas i
    | succ k ih =>
      intro hk i
      change Measurable (fun x ↦ if i.val = k then lwPartial F k (Nat.le_of_succ_le hk) i x
        else ∫⁻ t : ℝ, lwPartial F k (Nat.le_of_succ_le hk) i (Function.update x ⟨k, hk⟩ t) ∂volume)
      by_cases hik : i.val = k
      · simp only [hik, ↓reduceIte]; exact ih (Nat.le_of_succ_le hk) i
      · simp only [hik, ↓reduceIte]
        have hupd : Measurable (fun p : (Fin d → ℝ) × ℝ ↦ Function.update p.1 ⟨k, hk⟩ p.2) := by
          refine measurable_pi_iff.mpr fun j ↦ ?_
          by_cases hj : j = ⟨k, hk⟩
          · subst hj; simpa using measurable_snd
          · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
        exact ((ih (Nat.le_of_succ_le hk) i).comp hupd).lintegral_prod_right'
  have hG_indep : ∀ (k : ℕ) (hk : k ≤ d) (i : Fin d), k ≤ i.val →
      ∀ x t, lwPartial F k hk i (Function.update x i t) = lwPartial F k hk i x := by
    intro k
    induction k with
    | zero => intro _ i _ x t; exact hF_indep i x t
    | succ k ih =>
      intro hk i hki x t
      have hne : i.val ≠ k := by omega
      simp only [lwPartial, hne, ↓reduceIte]
      refine lintegral_congr fun s ↦ ?_
      have hne' : i ≠ ⟨k, hk⟩ := fun h ↦ hne (congrArg Fin.val h)
      rw [Function.update_comm hne', ih (Nat.le_of_succ_le hk) i (by omega) _ t]
  -- Core Nirenberg induction on `k ≤ d`.
  have hmain : ∀ (k : ℕ) (hk : k ≤ d) (x : Fin d → ℝ),
      intPrefix k hk (fun y ↦ ∏ i : Fin d, F i y ^ (1 / ((d : ℝ) - 1))) x ≤
        ∏ i : Fin d, lwPartial F k hk i x ^ (1 / ((d : ℝ) - 1)) := by
    intro k
    induction k with
    | zero => intro _ x; exact le_rfl
    | succ k ih =>
      intro hk x
      let i₀ : Fin d := ⟨k, hk⟩
      let S : Finset (Fin d) := Finset.univ.erase i₀
      have hScard : (S.card : ℝ) = (d : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        have : 1 ≤ d := by omega
        rw [Nat.cast_sub this, Nat.cast_one]
      have hSne : S.Nonempty := by
        rw [← Finset.card_pos]
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        omega
      have hupd_meas : Measurable (fun t : ℝ ↦ Function.update x i₀ t) := by
        refine measurable_pi_iff.mpr fun j ↦ ?_
        by_cases hj : j = i₀
        · subst hj; simp only [Function.update_self]; exact measurable_id
        · simp [Function.update_of_ne hj]
      calc intPrefix (k + 1) hk (fun y ↦ ∏ i : Fin d, F i y ^ (1 / ((d : ℝ) - 1))) x
          ≤ ∫⁻ t : ℝ, (∏ i : Fin d, lwPartial F k (Nat.le_of_succ_le hk) i (Function.update x i₀ t) ^
              (1 / ((d : ℝ) - 1))) ∂volume :=
            lintegral_mono fun t ↦ ih (Nat.le_of_succ_le hk) (Function.update x i₀ t)
        _ = ∫⁻ t : ℝ, lwPartial F k (Nat.le_of_succ_le hk) i₀ x ^ (1 / ((d : ℝ) - 1)) *
              (∏ i ∈ S, lwPartial F k (Nat.le_of_succ_le hk) i (Function.update x i₀ t) ^ (1 / (S.card : ℝ))) ∂volume := by
            refine lintegral_congr fun t ↦ ?_
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              hG_indep k (Nat.le_of_succ_le hk) i₀ le_rfl x t, hScard]
        _ = lwPartial F k (Nat.le_of_succ_le hk) i₀ x ^ (1 / ((d : ℝ) - 1)) *
              ∫⁻ t : ℝ, (∏ i ∈ S, lwPartial F k (Nat.le_of_succ_le hk) i (Function.update x i₀ t) ^ (1 / (S.card : ℝ))) ∂volume := by
            refine lintegral_const_mul _ ?_
            exact Finset.measurable_prod S fun i _ ↦
              ((hG_meas k (Nat.le_of_succ_le hk) i).comp hupd_meas).pow_const _
        _ ≤ lwPartial F k (Nat.le_of_succ_le hk) i₀ x ^ (1 / ((d : ℝ) - 1)) *
              ∏ i ∈ S, (∫⁻ t : ℝ, lwPartial F k (Nat.le_of_succ_le hk) i (Function.update x i₀ t) ∂volume) ^ (1 / (S.card : ℝ)) := by
            gcongr
            exact lintegral_prod_rpow_inv_card_le volume S hSne
              (fun i t ↦ lwPartial F k (Nat.le_of_succ_le hk) i (Function.update x i₀ t)) fun i _ ↦
              (hG_meas k (Nat.le_of_succ_le hk) i).comp hupd_meas
        _ = ∏ i : Fin d, lwPartial F (k + 1) hk i x ^ (1 / ((d : ℝ) - 1)) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ lwPartial F (k + 1) hk i x ^ (1 / ((d : ℝ) - 1)))
              (Finset.mem_univ i₀), hScard]
            congr 1
            · simp [lwPartial, i₀]
            · refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hne : i.val ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
              simp [lwPartial, hne, i₀]
  -- Identify `lwPartial F k hk i` with `intPrefix k hk (H i)` once `i.val < k`.
  have hG_eq : ∀ (k : ℕ) (hk : k ≤ d) (i : Fin d) (x : Fin d → ℝ),
      lwPartial F k hk i x =
        if i.val < k then intPrefix k hk (H i) x
        else ∫⁻ t : ℝ, intPrefix k hk (H i) (Function.update x i t) ∂volume := by
    intro k
    induction k with
    | zero => intro _ i x; simp [lwPartial, F, intPrefix]
    | succ k ih =>
      intro hk i x
      by_cases hik : i.val = k
      · simp only [lwPartial, hik, ↓reduceIte, Nat.lt_succ_self]
        rw [ih (Nat.le_of_succ_le hk) i x]
        simp only [hik, lt_self_iff_false, ↓reduceIte]
        have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
        subst hi_eq
        rfl
      · simp only [lwPartial, hik, ↓reduceIte]
        by_cases hilt : i.val < k
        · have hilt1 : i.val < k + 1 := by omega
          simp only [hilt1, ↓reduceIte, intPrefix]
          refine lintegral_congr fun t ↦ ?_
          rw [ih (Nat.le_of_succ_le hk) i (Function.update x ⟨k, hk⟩ t)]
          simp [hilt]
        · have hnot1 : ¬ i.val < k + 1 := by omega
          simp only [hnot1, ↓reduceIte]
          have hne : i ≠ ⟨k, hk⟩ := fun h ↦ hik (congrArg Fin.val h)
          calc (∫⁻ t : ℝ, lwPartial F k (Nat.le_of_succ_le hk) i (Function.update x ⟨k, hk⟩ t) ∂volume)
              = ∫⁻ t : ℝ, ∫⁻ s : ℝ, intPrefix k (Nat.le_of_succ_le hk) (H i)
                  (Function.update (Function.update x ⟨k, hk⟩ t) i s) ∂volume ∂volume := by
                  refine lintegral_congr fun t ↦ ?_
                  rw [ih (Nat.le_of_succ_le hk) i (Function.update x ⟨k, hk⟩ t)]
                  simp [hilt]
            _ = ∫⁻ s : ℝ, ∫⁻ t : ℝ, intPrefix k (Nat.le_of_succ_le hk) (H i)
                  (Function.update (Function.update x ⟨k, hk⟩ t) i s) ∂volume ∂volume := by
                  refine lintegral_lintegral_swap ?_
                  have hupd2 : Measurable (fun p : ℝ × ℝ ↦
                      Function.update (Function.update x ⟨k, hk⟩ p.1) i p.2) := by
                    refine measurable_pi_iff.mpr fun j ↦ ?_
                    by_cases hj1 : j = i
                    · subst hj1; simpa using measurable_snd
                    · simp only [Function.update_of_ne hj1]
                      by_cases hj2 : j = ⟨k, hk⟩
                      · subst hj2; simp only [Function.update_self]; exact measurable_fst
                      · simp [Function.update_of_ne hj2]
                  exact ((measurable_intPrefix k (Nat.le_of_succ_le hk) (hH_meas i)).comp hupd2).aemeasurable
            _ = ∫⁻ s : ℝ, intPrefix (k + 1) hk (H i) (Function.update x i s) ∂volume := by
                  refine lintegral_congr fun s ↦ ?_
                  simp only [intPrefix]
                  refine lintegral_congr fun t ↦ ?_
                  rw [Function.update_comm hne.symm]
  -- Combine `U x ^ (d/(d-1)) ≤ ∏ i, F i x ^ (1/(d-1))` with `hmain d le_rfl 0`.
  have hU_le : ∀ y : Fin d → ℝ, U y ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤
      ∏ i : Fin d, F i y ^ (1 / ((d : ℝ) - 1)) := by
    intro y
    calc U y ^ ((d : ℝ) / ((d : ℝ) - 1))
        = ∏ _i : Fin d, U y ^ (1 / ((d : ℝ) - 1)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            congr 1; field_simp [hd1_pos.ne']
      _ ≤ ∏ i : Fin d, F i y ^ (1 / ((d : ℝ) - 1)) :=
            Finset.prod_le_prod fun i _ ↦ ENNReal.rpow_le_rpow (hline i y) (by positivity)
  have hFprod_meas : Measurable (fun y ↦ ∏ i : Fin d, F i y ^ (1 / ((d : ℝ) - 1))) :=
    Finset.measurable_prod _ fun i _ ↦ (hF_meas i).pow_const _
  have hstep : ∫⁻ x, U x ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume ≤
      ∏ i : Fin d, (∫⁻ x, H i x ∂volume) ^ (1 / ((d : ℝ) - 1)) := by
    calc ∫⁻ x, U x ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume
        ≤ ∫⁻ x, (∏ i : Fin d, F i x ^ (1 / ((d : ℝ) - 1))) ∂volume := lintegral_mono hU_le
      _ = intPrefix d le_rfl (fun y ↦ ∏ i : Fin d, F i y ^ (1 / ((d : ℝ) - 1))) 0 :=
            (intPrefix_full_eq_lintegral hFprod_meas 0).symm
      _ ≤ ∏ i : Fin d, lwPartial F d le_rfl i 0 ^ (1 / ((d : ℝ) - 1)) := hmain d le_rfl 0
      _ = ∏ i : Fin d, (∫⁻ x, H i x ∂volume) ^ (1 / ((d : ℝ) - 1)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [hG_eq d le_rfl i 0]
            simp only [i.isLt, ↓reduceIte, intPrefix_full_eq_lintegral (hH_meas i) 0]
  calc (∫⁻ x, U x ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^ (((d : ℝ) - 1) / (d : ℝ))
      ≤ (∏ i : Fin d, (∫⁻ x, H i x ∂volume) ^ (1 / ((d : ℝ) - 1))) ^ (((d : ℝ) - 1) / (d : ℝ)) :=
        ENNReal.rpow_le_rpow hstep (by positivity)
    _ = ∏ i : Fin d, (∫⁻ x, H i x ∂volume) ^ (1 / (d : ℝ)) := by
        rw [ennreal_finset_prod_rpow Finset.univ _ (by positivity)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp [hd_pos.ne', hd1_pos.ne']

/-- 1D FTC dominance on a single closed interval `[a, b]`: if `f` is continuous on `[a, b]` and has
derivative `f'` on `(a, b)` with `‖f' t‖ ≤ h t` on `(a, b)` and `IntervalIntegrable f' volume a b`,
then `|f b - f a| ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (h t) ∂volume`. -/
theorem DomainSobolev.abs_sub_le_setLIntegral_Ioo {f f' h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' volume a b)
    (hdom : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ h t) :
    ENNReal.ofReal |f b - f a| ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (h t) ∂volume := by
  have hftc : ∫ t in a..b, f' t = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint
  have hnorm : |f b - f a| ≤ ∫ t in Ioo a b, ‖f' t‖ ∂volume := by
    rw [← hftc, intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have hint_Ioo : IntegrableOn (fun t ↦ ‖f' t‖) (Ioo a b) volume :=
    (hint.1.mono_set Ioo_subset_Ioc_self).norm
  calc ENNReal.ofReal |f b - f a|
      ≤ ENNReal.ofReal (∫ t in Ioo a b, ‖f' t‖ ∂volume) := ENNReal.ofReal_le_ofReal hnorm
    _ = ∫⁻ t in Ioo a b, ENNReal.ofReal ‖f' t‖ ∂volume :=
        ofReal_integral_eq_lintegral_ofReal hint_Ioo (ae_of_all _ fun _ ↦ norm_nonneg _)
    _ ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (h t) ∂volume :=
        setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal (hdom t ht)

/-- Piecewise 1D FTC dominance with at most two split points `t₁ ≤ t₂`:
if `f : ℝ → ℝ` is continuous everywhere, vanishes at some `M ≤ s`, and on each open piece
`(-∞, t₁)`, `(t₁, t₂)`, `(t₂, ∞)` agrees with a differentiable function whose derivative is locally
integrable and bounded in norm by `h ≥ 0`, then `ofReal |f s| ≤ ∫⁻ t, ofReal (h t) ∂volume`. -/
theorem DomainSobolev.piecewise_two_split_line_bound {f h : ℝ → ℝ} (hf_cont : Continuous f)
    {t₁ t₂ : ℝ} (ht12 : t₁ ≤ t₂)
    (hpiece1 : ∀ a b : ℝ, a ≤ b → b ≤ t₁ →
      ∃ f' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) ∧
        IntervalIntegrable f' volume a b ∧ ∀ t ∈ Ioo a b, ‖f' t‖ ≤ h t)
    (hpiece2 : ∀ a b : ℝ, t₁ ≤ a → a ≤ b → b ≤ t₂ →
      ∃ f' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) ∧
        IntervalIntegrable f' volume a b ∧ ∀ t ∈ Ioo a b, ‖f' t‖ ≤ h t)
    (hpiece3 : ∀ a b : ℝ, t₂ ≤ a → a ≤ b →
      ∃ f' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) ∧
        IntervalIntegrable f' volume a b ∧ ∀ t ∈ Ioo a b, ‖f' t‖ ≤ h t)
    {s M : ℝ} (hMs : M ≤ s) (hM1 : M ≤ t₁) (hfM : f M = 0) :
    ENNReal.ofReal |f s| ≤ ∫⁻ t : ℝ, ENNReal.ofReal (h t) ∂volume := by
  have h1 (a b : ℝ) (hab : a ≤ b) (hb : b ≤ t₁) :
      ENNReal.ofReal |f b - f a| ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (h t) ∂volume := by
    obtain ⟨f', hd, hi, hdom⟩ := hpiece1 a b hab hb
    exact abs_sub_le_setLIntegral_Ioo hab hf_cont.continuousOn hd hi hdom
  have h2 (a b : ℝ) (ha : t₁ ≤ a) (hab : a ≤ b) (hb : b ≤ t₂) :
      ENNReal.ofReal |f b - f a| ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (h t) ∂volume := by
    obtain ⟨f', hd, hi, hdom⟩ := hpiece2 a b ha hab hb
    exact abs_sub_le_setLIntegral_Ioo hab hf_cont.continuousOn hd hi hdom
  have h3 (a b : ℝ) (ha : t₂ ≤ a) (hab : a ≤ b) :
      ENNReal.ofReal |f b - f a| ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (h t) ∂volume := by
    obtain ⟨f', hd, hi, hdom⟩ := hpiece3 a b ha hab
    exact abs_sub_le_setLIntegral_Ioo hab hf_cont.continuousOn hd hi hdom
  by_cases hs1 : s ≤ t₁
  · calc ENNReal.ofReal |f s|
        = ENNReal.ofReal |f s - f M| := by rw [hfM, sub_zero]
      _ ≤ ∫⁻ t in Ioo M s, ENNReal.ofReal (h t) ∂volume := h1 M s hMs hs1
      _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (h t) ∂volume := setLIntegral_le_lintegral _ _
  · push Not at hs1
    by_cases hs2 : s ≤ t₂
    · have htri : |f s| ≤ |f t₁ - f M| + |f s - f t₁| := by
        calc |f s| = |(f t₁ - f M) + (f s - f t₁)| := by rw [hfM]; ring_nf
          _ ≤ _ := abs_add_le _ _
      have hdisj : Disjoint (Ioo M t₁) (Ioo t₁ s) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_gt ht1.2 ht2.1
      calc ENNReal.ofReal |f s|
          ≤ ENNReal.ofReal (|f t₁ - f M| + |f s - f t₁|) := ENNReal.ofReal_le_ofReal htri
        _ = ENNReal.ofReal |f t₁ - f M| + ENNReal.ofReal |f s - f t₁| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ (∫⁻ t in Ioo M t₁, ENNReal.ofReal (h t) ∂volume) +
              (∫⁻ t in Ioo t₁ s, ENNReal.ofReal (h t) ∂volume) :=
            add_le_add (h1 M t₁ hM1 le_rfl) (h2 t₁ s le_rfl hs1.le hs2)
        _ = ∫⁻ t in Ioo M t₁ ∪ Ioo t₁ s, ENNReal.ofReal (h t) ∂volume :=
            (lintegral_union measurableSet_Ioo hdisj).symm
        _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (h t) ∂volume := setLIntegral_le_lintegral _ _
    · push Not at hs2
      have htri : |f s| ≤ |f t₁ - f M| + |f t₂ - f t₁| + |f s - f t₂| := by
        calc |f s| = |((f t₁ - f M) + (f t₂ - f t₁)) + (f s - f t₂)| := by rw [hfM]; ring_nf
          _ ≤ |(f t₁ - f M) + (f t₂ - f t₁)| + |f s - f t₂| := abs_add_le _ _
          _ ≤ |f t₁ - f M| + |f t₂ - f t₁| + |f s - f t₂| := add_le_add (abs_add_le _ _) le_rfl
      have hdisj12 : Disjoint (Ioo M t₁) (Ioo t₁ t₂) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_gt ht1.2 ht2.1
      have hdisj123 : Disjoint (Ioo M t₁ ∪ Ioo t₁ t₂) (Ioo t₂ s) :=
        Set.disjoint_left.mpr fun t ht12 ht3 ↦ by
          rcases ht12 with ht1 | ht2
          · exact not_lt_of_ge (ht1.2.le.trans ht12) ht3.1
          · exact not_lt_of_gt ht2.2 ht3.1
      calc ENNReal.ofReal |f s|
          ≤ ENNReal.ofReal (|f t₁ - f M| + |f t₂ - f t₁| + |f s - f t₂|) :=
            ENNReal.ofReal_le_ofReal htri
        _ = ENNReal.ofReal |f t₁ - f M| + ENNReal.ofReal |f t₂ - f t₁| + ENNReal.ofReal |f s - f t₂| := by
            rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
              ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        _ ≤ (∫⁻ t in Ioo M t₁, ENNReal.ofReal (h t) ∂volume) +
              (∫⁻ t in Ioo t₁ t₂, ENNReal.ofReal (h t) ∂volume) +
              (∫⁻ t in Ioo t₂ s, ENNReal.ofReal (h t) ∂volume) :=
            add_le_add (add_le_add (h1 M t₁ hM1 le_rfl) (h2 t₁ t₂ le_rfl ht12 le_rfl))
              (h3 t₂ s le_rfl hs2.le)
        _ = ∫⁻ t in (Ioo M t₁ ∪ Ioo t₁ t₂) ∪ Ioo t₂ s, ENNReal.ofReal (h t) ∂volume := by
            rw [← lintegral_union measurableSet_Ioo hdisj12,
              ← lintegral_union measurableSet_Ioo hdisj123]
        _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (h t) ∂volume := setLIntegral_le_lintegral _ _

end LoomisWhitneyEngine


/-! ## Equation (4.5) on Euclidean space and half-spaces -/

section GeometricSobolevHigherDim

/-- Conversion from `lintegral` on `Ω` to `eLpNorm` at `domainSobolevExponent d` for `d ≥ 2`. -/
theorem DomainSobolev.eLpNorm_sobolev_le_of_lintegral {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} [hΩ : IsClosed Ω] {d : ℕ} (hd : 2 ≤ d)
    {w : Ω → ℝ} (hw : Integrable w ((volume : Measure E).comap (Subtype.val : Ω → E)))
    (hw0 : ∀ x, 0 ≤ w x) {B : ℝ}
    (hB : (∫⁻ y in Ω, ENNReal.ofReal (zeroExt w y) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^
        (((d : ℝ) - 1) / (d : ℝ)) ≤ ENNReal.ofReal B) :
    eLpNorm w (domainSobolevExponent d) ((volume : Measure E).comap (Subtype.val : Ω → E)) ≤
      ENNReal.ofReal B := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hp0 : domainSobolevExponent d ≠ 0 := by
    rw [domainSobolevExponent_eq_div hd]
    exact (ENNReal.ofReal_pos.mpr (div_pos hd_pos hd1_pos)).ne'
  have hptop : domainSobolevExponent d ≠ ⊤ := by
    rw [domainSobolevExponent_eq_div hd]; exact ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hw.aestronglyMeasurable]
  have hp_toReal : (domainSobolevExponent d).toReal = (d : ℝ) / ((d : ℝ) - 1) := by
    rw [domainSobolevExponent_eq_div hd, ENNReal.toReal_ofReal (div_pos hd_pos hd1_pos).le]
  rw [domainSobolevExponent_toReal_inv (by omega), hp_toReal]
  have hmap : ((volume : Measure E).comap (Subtype.val : Ω → E)).map (Subtype.val : Ω → E) =
      (volume : Measure E).restrict Ω := map_comap_subtype_coe hΩ.measurableSet volume
  have hlint_eq :
      ∫⁻ x : Ω, ‖w x‖ₑ ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂((volume : Measure E).comap (Subtype.val : Ω → E)) =
        ∫⁻ y in Ω, ENNReal.ofReal (zeroExt w y) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume := by
    rw [← hmap]
    have hcomp_meas : AEMeasurable (fun y : E ↦ ENNReal.ofReal (zeroExt w y) ^ ((d : ℝ) / ((d : ℝ) - 1)))
        (((volume : Measure E).comap (Subtype.val : Ω → E)).map (Subtype.val : Ω → E)) := by
      rw [hmap]
      have hW_int : Integrable (zeroExt w) (volume : Measure E) := integrable_zeroExt hw
      exact (hW_int.aemeasurable.ennreal_ofReal.pow_const _).restrict
    rw [lintegral_map' hcomp_meas (MeasurableEmbedding.subtype_coe hΩ.measurableSet).measurable.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    classical
    simp [zeroExt, Real.enorm_eq_ofReal (hw0 x)]
  rw [hlint_eq]
  exact hB

/-- Loomis–Whitney GNS directly on `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`) with a single majorant `H`. -/
theorem DomainSobolev.loomis_whitney_euclidean {d : ℕ} (hd : 2 ≤ d)
    {U H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hU : Measurable U) (hH : Measurable H)
    (hline : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      U x ≤ ∫⁻ t : ℝ, H (WithLp.toLp 2 (Function.update x.ofLp i t)) ∂volume) :
    (∫⁻ x, U x ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
      ∫⁻ x, H x ∂volume := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have htoLp_meas : Measurable (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  let U' : (Fin d → ℝ) → ℝ≥0∞ := fun y ↦ U (WithLp.toLp 2 y)
  let H' : Fin d → (Fin d → ℝ) → ℝ≥0∞ := fun _ y ↦ H (WithLp.toLp 2 y)
  have hbase := loomis_whitney_gns_ennreal hd (hU.comp htoLp_meas) (fun _ ↦ hH.comp htoLp_meas)
    (fun i y ↦ hline i (WithLp.toLp 2 y))
  have hL : ∫⁻ x, U x ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume =
      ∫⁻ y, U' y ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume :=
    (hmp.lintegral_comp (hU.pow_const _)).symm
  have hR : ∏ _i : Fin d, (∫⁻ y, H (WithLp.toLp 2 y) ∂volume) ^ (1 / (d : ℝ)) =
      ∫⁻ x, H x ∂volume := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne',
      ENNReal.rpow_one, hmp.lintegral_comp hH]
  rw [hL]
  exact hbase.trans_eq hR

/-- Coordinate-line derivative helper on `EuclideanSpace ℝ (Fin d)`. -/
theorem DomainSobolev.hasDerivAt_update_euclidean {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {f' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {i : Fin d} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : HasFDerivAt f f' (WithLp.toLp 2 (Function.update x.ofLp i t))) :
    HasDerivAt (fun s : ℝ ↦ f (WithLp.toLp 2 (Function.update x.ofLp i s)))
      (f' (EuclideanSpace.single i 1)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp i s))
      (EuclideanSpace.single i 1) t := by
    have heq : (fun s : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp i s)) =
        fun s : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp i 0) + s • EuclideanSpace.single i 1 := by
      funext s
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      (WithLp.toLp 2 (Function.update x.ofLp i 0))
  exact hf.comp_hasDerivAt t hline

theorem DomainSobolev.norm_euclidean_single_one {d : ℕ} (i : Fin d) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i

private theorem contDiff_shift_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v₀ : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ f (z + v₀)) :=
  hf.comp (contDiff_id.add contDiff_const)

private theorem hasFDerivAt_shift_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v₀ x : E) :
    HasFDerivAt (fun z ↦ f (z + v₀)) (fderiv ℝ f (x + v₀)) x := by
  have h1 := (hf.differentiable (by norm_num) (x + v₀)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const v₀)
  rw [ContinuousLinearMap.comp_id] at h1
  exact h1

private theorem contDiff_mul_bump_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {ψ : ContDiffBump (0 : E)} {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ψ (R⁻¹ • x) * u x) :=
  (ψ.contDiff.comp (contDiff_const.smul contDiff_id)).mul hu

private theorem hasFDerivAt_mul_bump_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {ψ : ContDiffBump (0 : E)} {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (R : ℝ) (x : E) :
    HasFDerivAt (fun z ↦ ψ (R⁻¹ • z) * u z)
      (ψ (R⁻¹ • x) • fderiv ℝ u x +
        u x • ((fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E))) x := by
  have hχ : HasFDerivAt (fun z : E ↦ ψ (R⁻¹ • z))
      ((fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
    ((ψ.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)
  exact hχ.mul (hu.differentiable (by norm_num) x).hasFDerivAt

private theorem contDiff_comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (e : E ≃ₗᵢ[ℝ] E) :
    ContDiff ℝ (⊤ : ℕ∞) (f ∘ e) :=
  hf.comp e.toContinuousLinearEquiv.contDiff

private theorem hasFDerivAt_comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (e : E ≃ₗᵢ[ℝ] E) (x : E) :
    HasFDerivAt (f ∘ e) ((fderiv ℝ f (e x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap) x :=
  (hf.differentiable (by norm_num) (e x)).hasFDerivAt.comp x e.toContinuousLinearEquiv.hasFDerivAt

/-- Whole space `Ω = univ` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`): homogeneous Sobolev inequality
with `CS = 1`, `κ = 0`. -/
private theorem hasClosedDomainSobolev_euclidean_univ {d : ℕ} (hd : 2 ≤ d) :
    HasClosedDomainSobolev
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap
        (Subtype.val : ↥(univ : Set (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))) d 1 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have : IsClosed (univ : Set E) := isClosed_univ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  intro w hw hw0 g hg hweak
  let ref := (volume : Measure E).comap (Subtype.val : ↥(univ : Set E) → E)
  let W : E → ℝ := zeroExt w
  let G : E → E := zeroExt g
  have hW_int : Integrable W volume := integrable_zeroExt hw
  have hG_int : Integrable G volume := integrable_zeroExt hg
  -- Fixed radial cutoff bump `ψ` with `rIn = 1, rOut = 2`.
  let ψ : ContDiffBump (0 : E) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  obtain ⟨Mψ, hMψ⟩ := (ψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (ψ.contDiff.continuous_fderiv one_ne_zero)
  have hMψ_nn : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
  -- For any smoothing bump `φ`, show `‖Wφ‖_{d/(d-1)} ≤ ∫ ‖g‖`.
  have hsmooth_bound : ∀ (φ : ContDiffBump (0 : E)),
      (∫⁻ x, ENNReal.ofReal ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x) ^
          ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        ENNReal.ofReal (∫ x : (univ : Set E), ‖g x‖ ∂ref) := by
    intro φ
    obtain ⟨hWφ_sm, hWφ_nn, hWφ_L1, hGφ_L1, hfd⟩ := mollified_weak_gradient_eq hw hw0 hg hweak φ
    let Wφ : E → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W
    let Gφ : E → E := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G
    have hGφ_cont : Continuous Gφ :=
      φ.hasCompactSupport_normed.continuous_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hG_int.locallyIntegrable
    have hR_bound : ∀ n : ℕ,
        let R : ℝ := (n : ℝ) + 1
        let uR : E → ℝ := fun x ↦ ψ (R⁻¹ • x) * Wφ x
        (∫⁻ x, ENNReal.ofReal (uR x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
          ENNReal.ofReal (Mψ / R * (∫ x : (univ : Set E), w x ∂ref) +
            ∫ x : (univ : Set E), ‖g x‖ ∂ref) := by
      intro n R uR
      have hR_pos : 0 < R := by dsimp [R]; positivity
      have huR_nn : ∀ x, 0 ≤ uR x := fun x ↦ mul_nonneg (ψ.nonneg' _) (hWφ_nn x)
      have huR_sm : ContDiff ℝ (⊤ : ℕ∞) uR := contDiff_mul_bump_rescale hWφ_sm R
      let HR : E → ℝ := fun x ↦ (Mψ / R) * Wφ x + ‖Gφ x‖
      have hHR_nn : ∀ x, 0 ≤ HR x := fun x ↦ add_nonneg (mul_nonneg (by positivity) (hWφ_nn x)) (norm_nonneg _)
      have hHR_cont : Continuous HR :=
        (continuous_const.mul hWφ_sm.continuous).add hGφ_cont.norm
      have hfderiv_le : ∀ x : E, ‖fderiv ℝ uR x‖ ≤ HR x := by
        intro x
        have hu_d := hasFDerivAt_mul_bump_rescale (ψ := ψ) hWφ_sm R x
        rw [hu_d.fderiv]
        have h1 : ‖ψ (R⁻¹ • x) • fderiv ℝ Wφ x‖ ≤ ‖Gφ x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ψ.nonneg' _)]
          have hWfd_le : ‖fderiv ℝ Wφ x‖ ≤ ‖Gφ x‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
            rw [hfd x (by simp)]
            exact abs_real_inner_le_norm (Gφ x) v
          calc ψ (R⁻¹ • x) * ‖fderiv ℝ Wφ x‖
              ≤ 1 * ‖Gφ x‖ := mul_le_mul (ψ.le_one) hWfd_le (norm_nonneg _) zero_le_one
            _ = ‖Gφ x‖ := one_mul _
        have h2 : ‖Wφ x • ((fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E))‖ ≤
            (Mψ / R) * Wφ x := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hWφ_nn x)]
          have hop : ‖(fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤ Mψ / R := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
            simp only [ContinuousLinearMap.comp_apply, smul_apply,
              ContinuousLinearMap.id_apply, map_smul, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hR_pos)]
            calc R⁻¹ * ‖fderiv ℝ ψ (R⁻¹ • x) v‖
                ≤ R⁻¹ * (‖fderiv ℝ ψ (R⁻¹ • x)‖ * ‖v‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inv_pos.mpr hR_pos).le
              _ ≤ R⁻¹ * (Mψ * ‖v‖) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hMψ _) (norm_nonneg _))
                    (inv_pos.mpr hR_pos).le
              _ = Mψ / R * ‖v‖ := by ring
          calc Wφ x * ‖(fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)‖
              ≤ Wφ x * (Mψ / R) := mul_le_mul_of_nonneg_left hop (hWφ_nn x)
            _ = Mψ / R * Wφ x := mul_comm _ _
        calc ‖ψ (R⁻¹ • x) • fderiv ℝ Wφ x +
              Wφ x • ((fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E))‖
            ≤ ‖ψ (R⁻¹ • x) • fderiv ℝ Wφ x‖ +
              ‖Wφ x • ((fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E))‖ :=
              norm_add_le _ _
          _ ≤ ‖Gφ x‖ + (Mψ / R) * Wφ x := add_le_add h1 h2
          _ = HR x := add_comm _ _
      have hline : ∀ (i : Fin d) (x : E),
          ENNReal.ofReal (uR x) ≤
            ∫⁻ t : ℝ, ENNReal.ofReal (HR (WithLp.toLp 2 (Function.update x.ofLp i t))) ∂volume := by
        intro i x
        let M : ℝ := -(2 * R + ‖x‖ + 1)
        have hMx : M ≤ x.ofLp i := by
          have hcoord : |x.ofLp i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
          linarith [(abs_le.mp hcoord).1]
        have huM : uR (WithLp.toLp 2 (Function.update x.ofLp i M)) = 0 := by
          dsimp [uR]
          have hnormM : 2 * R ≤ ‖WithLp.toLp 2 (Function.update x.ofLp i M)‖ := by
            have hcoord : |M| ≤ ‖WithLp.toLp 2 (Function.update x.ofLp i M)‖ := by
              have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (Function.update x.ofLp i M)) i
              simpa [Real.norm_eq_abs] using h1
            have hMneg : M < 0 := by dsimp [M]; linarith [norm_nonneg x]
            rw [abs_of_neg hMneg] at hcoord
            dsimp [M] at hcoord
            linarith [norm_nonneg x]
          have hdist : ψ.rOut ≤ dist (R⁻¹ • WithLp.toLp 2 (Function.update x.ofLp i M)) 0 := by
            rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
            change 2 ≤ R⁻¹ * ‖WithLp.toLp 2 (Function.update x.ofLp i M)‖
            rw [← div_eq_inv_mul, le_div_iff₀ hR_pos]
            linarith
          rw [ψ.zero_of_le_dist hdist, zero_mul]
        let f : ℝ → ℝ := fun t ↦ uR (WithLp.toLp 2 (Function.update x.ofLp i t))
        let f' : ℝ → ℝ := fun t ↦
          fderiv ℝ uR (WithLp.toLp 2 (Function.update x.ofLp i t)) (EuclideanSpace.single i 1)
        have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
          hasDerivAt_update_euclidean ((huR_sm.differentiable (by norm_num) _).hasFDerivAt)
        have hf'_cont : Continuous f' := by
          have hupd : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp i t)) := by
            refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
            by_cases hj : j = i
            · subst hj; simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hj]; exact continuous_const
          exact ((huR_sm.continuous_fderiv (by simp)).comp hupd).clm_apply continuous_const
        have hdom : ∀ t : ℝ, ‖f' t‖ ≤ HR (WithLp.toLp 2 (Function.update x.ofLp i t)) := fun t ↦ by
          calc ‖f' t‖
              ≤ ‖fderiv ℝ uR (WithLp.toLp 2 (Function.update x.ofLp i t))‖ *
                  ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ uR (WithLp.toLp 2 (Function.update x.ofLp i t))‖ := by
                  rw [norm_euclidean_single_one, mul_one]
            _ ≤ HR (WithLp.toLp 2 (Function.update x.ofLp i t)) := hfderiv_le _
        have hfx : f (x.ofLp i) = uR x := by
          dsimp [f]; congr 1; ext j; simp [Function.update_eq_self]
        have hfM : f M = 0 := huM
        calc ENNReal.ofReal (uR x)
            = ENNReal.ofReal |f (x.ofLp i) - f M| := by
                rw [hfx, hfM, sub_zero, abs_of_nonneg (huR_nn x)]
          _ ≤ ∫⁻ t in Ioo M (x.ofLp i), ENNReal.ofReal (HR (WithLp.toLp 2 (Function.update x.ofLp i t))) ∂volume :=
                abs_sub_le_setLIntegral_Ioo hMx (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
                  (fun t _ ↦ hf_deriv t) (hf'_cont.intervalIntegrable _ _) (fun t _ ↦ hdom t)
          _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (HR (WithLp.toLp 2 (Function.update x.ofLp i t))) ∂volume :=
                setLIntegral_le_lintegral _ _
      have hgns := loomis_whitney_euclidean hd (huR_sm.continuous.measurable.ennreal_ofReal)
        (hHR_cont.measurable.ennreal_ofReal) hline
      refine hgns.trans ?_
      calc ∫⁻ x, ENNReal.ofReal (HR x) ∂volume
          = ∫⁻ x, (ENNReal.ofReal (Mψ / R) * ENNReal.ofReal (Wφ x) + ENNReal.ofReal ‖Gφ x‖) ∂volume := by
              refine lintegral_congr fun x ↦ ?_
              rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (hWφ_nn x)) (norm_nonneg _),
                ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (Mψ / R) * (∫⁻ x, ENNReal.ofReal (Wφ x) ∂volume) +
              ∫⁻ x, ENNReal.ofReal ‖Gφ x‖ ∂volume := by
              rw [lintegral_add_left ((hWφ_sm.continuous.measurable.ennreal_ofReal).const_mul _),
                lintegral_const_mul _ hWφ_sm.continuous.measurable.ennreal_ofReal]
        _ ≤ ENNReal.ofReal (Mψ / R) * ENNReal.ofReal (∫ x : (univ : Set E), w x ∂ref) +
              ENNReal.ofReal (∫ x : (univ : Set E), ‖g x‖ ∂ref) :=
              add_le_add (mul_le_mul' le_rfl hWφ_L1) hGφ_L1
        _ = ENNReal.ofReal (Mψ / R * (∫ x : (univ : Set E), w x ∂ref) +
              ∫ x : (univ : Set E), ‖g x‖ ∂ref) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (mul_nonneg (by positivity) (integral_nonneg hw0))
                  (integral_nonneg fun _ ↦ norm_nonneg _)]
    -- Pass `n → ∞` via Fatou's lemma.
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (Mψ / ((n : ℝ) + 1) * (∫ x : (univ : Set E), w x ∂ref) +
          ∫ x : (univ : Set E), ‖g x‖ ∂ref))
        atTop (𝓝 (ENNReal.ofReal (∫ x : (univ : Set E), ‖g x‖ ∂ref))) := by
      have h0 : Tendsto (fun n : ℕ ↦ Mψ / ((n : ℝ) + 1) * (∫ x : (univ : Set E), w x ∂ref) +
          ∫ x : (univ : Set E), ‖g x‖ ∂ref) atTop
          (𝓝 (0 + ∫ x : (univ : Set E), ‖g x‖ ∂ref)) := by
        have hdiv : Tendsto (fun n : ℕ ↦ Mψ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := Mψ)).mul tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (hdiv.mul_const (∫ x : (univ : Set E), w x ∂ref)).add tendsto_const_nhds
      rw [zero_add] at h0
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    have hpt_lim : ∀ x : E, Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (ψ ((((n : ℝ) + 1)⁻¹) • x) * Wφ x) ^ ((d : ℝ) / ((d : ℝ) - 1)))
        atTop (𝓝 (ENNReal.ofReal (Wφ x) ^ ((d : ℝ) / ((d : ℝ) - 1)))) := by
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      have hle : ‖x‖ ≤ (n : ℝ) + 1 := (Nat.le_ceil ‖x‖).trans (by exact_mod_cast (hn.trans (Nat.le_succ n)))
      have hball : (((n : ℝ) + 1)⁻¹ • x) ∈ closedBall (0 : E) ψ.rIn := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))]
        change ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
        rw [← div_eq_inv_mul, div_le_one (by positivity)]
        exact hle
      rw [ψ.one_of_mem_closedBall hball, one_mul]
    have hfatou : ∫⁻ x, ENNReal.ofReal (Wφ x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume ≤
        liminf (fun n : ℕ ↦ ∫⁻ x,
          ENNReal.ofReal (ψ ((((n : ℝ) + 1)⁻¹) • x) * Wφ x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) atTop := by
      have heq : (fun x ↦ ENNReal.ofReal (Wφ x) ^ ((d : ℝ) / ((d : ℝ) - 1))) =
          fun x ↦ liminf (fun n : ℕ ↦
            ENNReal.ofReal (ψ ((((n : ℝ) + 1)⁻¹) • x) * Wφ x) ^ ((d : ℝ) / ((d : ℝ) - 1))) atTop :=
        funext fun x ↦ (hpt_lim x).liminf_eq.symm
      rw [heq]
      refine lintegral_liminf_le fun n ↦ ?_
      exact ((contDiff_mul_bump_rescale (ψ := ψ) hWφ_sm ((n : ℝ) + 1)).continuous.measurable.ennreal_ofReal).pow_const _
    have hpow_lim : Tendsto (fun n : ℕ ↦
        (ENNReal.ofReal (Mψ / ((n : ℝ) + 1) * (∫ x : (univ : Set E), w x ∂ref) +
          ∫ x : (univ : Set E), ‖g x‖ ∂ref)) ^ ((d : ℝ) / ((d : ℝ) - 1)))
        atTop (𝓝 (ENNReal.ofReal (∫ x : (univ : Set E), ‖g x‖ ∂ref) ^ ((d : ℝ) / ((d : ℝ) - 1)))) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp hlim_rhs
    have hliminf_le : liminf (fun n : ℕ ↦ ∫⁻ x,
        ENNReal.ofReal (ψ ((((n : ℝ) + 1)⁻¹) • x) * Wφ x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) atTop ≤
        ENNReal.ofReal (∫ x : (univ : Set E), ‖g x‖ ∂ref) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
      rw [← hpow_lim.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      have h1 := ENNReal.rpow_le_rpow (hR_bound n) (div_pos hd_pos hd1_pos).le
      rwa [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd_pos.ne', div_self hd1_pos.ne', ENNReal.rpow_one] at h1
    have hfinal := ENNReal.rpow_le_rpow (hfatou.trans hliminf_le) (div_pos hd1_pos hd_pos).le
    rwa [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd1_pos.ne', div_self hd_pos.ne', ENNReal.rpow_one] at hfinal
  -- Now let `φ n` shrink to 0 via Fatou (`ae_convolution_tendsto_right_of_locallyIntegrable`).
  let φ (n : ℕ) : ContDiffBump (0 : E) :=
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]; linarith }
  have hφ_lim : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_ratio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n ↦ by dsimp [φ]; field_simp; linarith
  have hconv_ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure E)) (g := W) (K := 2) hφ_lim hφ_ratio hW_int.locallyIntegrable
  have hfatou2 : ∫⁻ x, ENNReal.ofReal (W x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume ≤
      liminf (fun n : ℕ ↦ ∫⁻ x,
        ENNReal.ofReal (((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x) ^
          ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) atTop := by
    have hlim_ae : ∀ᵐ x ∂volume, ENNReal.ofReal (W x) ^ ((d : ℝ) / ((d : ℝ) - 1)) =
        liminf (fun n : ℕ ↦
          ENNReal.ofReal (((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x) ^
            ((d : ℝ) / ((d : ℝ) - 1))) atTop := by
      filter_upwards [hconv_ae] with x hx
      exact ((ENNReal.continuous_rpow_const.tendsto _).comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx)).liminf_eq.symm
    rw [lintegral_congr_ae hlim_ae]
    refine lintegral_liminf_le fun n ↦ ?_
    exact (((φ n).hasCompactSupport_normed.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).continuous_normed hW_int.locallyIntegrable).measurable.ennreal_ofReal).pow_const _
  have hbound2 : liminf (fun n : ℕ ↦ ∫⁻ x,
      ENNReal.ofReal (((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x) ^
        ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) atTop ≤
      ENNReal.ofReal (∫ x : (univ : Set E), ‖g x‖ ∂ref) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := hb.exists
    have h1 := ENNReal.rpow_le_rpow (hsmooth_bound (φ n)) (div_pos hd_pos hd1_pos).le
    rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd_pos.ne', div_self hd1_pos.ne', ENNReal.rpow_one] at h1
    exact hn.trans h1
  have hW_bound := ENNReal.rpow_le_rpow (hfatou2.trans hbound2) (div_pos hd1_pos hd_pos).le
  rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd1_pos.ne', div_self hd_pos.ne', ENNReal.rpow_one] at hW_bound
  rw [one_mul, zero_mul, add_zero]
  refine eLpNorm_sobolev_le_of_lintegral hd hw hw0 ?_
  simpa using hW_bound

/-- **Whole space `Ω = univ` in any positive-dimensional real inner product space `V`:**
unconditional homogeneous `HasClosedDomainSobolev` with `κ = 0` and
`CS = (addHaarScalarFactor m volume) ^ (-1 / d)` (equals `1` for `m = volume`). -/
theorem hasClosedDomainSobolev_univ {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (m : Measure V) [m.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ V) :
    HasClosedDomainSobolev (m.comap (Subtype.val : ↥(univ : Set V) → V)) (Module.finrank ℝ V)
      ((Measure.addHaarScalarFactor m (volume : Measure V) : ℝ) ^ (-(1 / (Module.finrank ℝ V : ℝ)))) 0 := by
  have : IsClosed (univ : Set V) := isClosed_univ
  rcases eq_or_lt_of_le hd with hd1 | hd2
  · have h1 : Module.finrank ℝ V = 1 := hd1.symm
    have hsob := hasClosedDomainSobolev_dim_one_unbounded m h1 convex_univ
      (by simp) (by
        intro hbdd
        have hnt : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (by omega)
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : V)
        have hmem := hC (mem_univ (((|C| + 1) / ‖v‖) • v))
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos (by positivity) (norm_pos_iff.mpr hv)),
          div_mul_cancel₀ _ (norm_pos_iff.mpr hv).ne'] at hmem
        linarith [le_abs_self C])
    rw [h1]
    simpa [Real.rpow_neg_one] using hsob
  · let d := Module.finrank ℝ V
    have hd2' : 2 ≤ d := hd2
    let b : OrthonormalBasis (Fin d) ℝ V :=
      (stdOrthonormalBasis ℝ V).reindex (finCongr rfl)
    let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := b.repr
    have himg : e '' (univ : Set V) = univ := by
      rw [Set.image_univ]; exact e.surjective.range_eq
    have hvol : HasClosedDomainSobolev
        ((volume : Measure V).comap (Subtype.val : ↥(univ : Set V) → V)) d 1 0 :=
      hasClosedDomainSobolev_of_linearIsometryEquiv e (by
        rw [himg]; exact hasClosedDomainSobolev_euclidean_univ hd2')
    simpa using hasClosedDomainSobolev_of_volume m hd zero_le_one hvol

/-- Closed half-space `{x : E | 0 ≤ x.ofLp 0}` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`):
homogeneous Sobolev inequality with `CS = 2`, `κ = 0` via even reflection across `x₀ = 0`. -/
private theorem hasClosedDomainSobolev_euclidean_halfSpace {d : ℕ} (hd : 2 ≤ d) :
    HasClosedDomainSobolev
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap
        (Subtype.val : ↥{x : EuclideanSpace ℝ (Fin d) | 0 ≤ x.ofLp ⟨0, by omega⟩} → _)) d 2 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let i₀ : Fin d := ⟨0, by omega⟩
  let H₀ : Set E := {x | 0 ≤ x.ofLp i₀}
  have hH₀_closed : IsClosed H₀ := isClosed_le continuous_const (PiLp.continuous_apply 2 _ i₀)
  have hH₀_int : {x : E | 0 < x.ofLp i₀} ⊆ interior H₀ :=
    interior_maximal (fun x (hx : 0 < x.ofLp i₀) ↦ (le_of_lt hx : 0 ≤ x.ofLp i₀))
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  -- Linear isometry flipping coordinate `i₀`.
  let flip0 : E ≃ₗᵢ[ℝ] E :=
    { toFun := fun x ↦ WithLp.toLp 2 (Function.update x.ofLp i₀ (-x.ofLp i₀))
      invFun := fun x ↦ WithLp.toLp 2 (Function.update x.ofLp i₀ (-x.ofLp i₀))
      left_inv := fun x ↦ by
        ext j; by_cases hj : j = i₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      right_inv := fun x ↦ by
        ext j; by_cases hj : j = i₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      map_add' := fun x y ↦ by
        ext j
        change Function.update (x.ofLp + y.ofLp) i₀ (-(x.ofLp i₀ + y.ofLp i₀)) j =
          Function.update x.ofLp i₀ (-x.ofLp i₀) j + Function.update y.ofLp i₀ (-y.ofLp i₀) j
        by_cases hj : j = i₀
        · subst hj; simp only [Function.update_self]; ring
        · simp only [Function.update_of_ne hj]; rfl
      map_smul' := fun c x ↦ by
        ext j
        change Function.update (c • x.ofLp) i₀ (-(c * x.ofLp i₀)) j =
          c * Function.update x.ofLp i₀ (-x.ofLp i₀) j
        by_cases hj : j = i₀
        · subst hj; simp only [Function.update_self]; ring
        · simp only [Function.update_of_ne hj]; rfl
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [Function.update_of_ne hj] }
  have hflip0_mp : MeasurePreserving flip0 (volume : Measure E) (volume : Measure E) :=
    flip0.measurePreserving
  intro w hw hw0 g hg hweak
  let ref := (volume : Measure E).comap (Subtype.val : H₀ → E)
  let W : E → ℝ := zeroExt w
  let G : E → E := zeroExt g
  have hW_int : Integrable W volume := integrable_zeroExt hw
  have hG_int : Integrable G volume := integrable_zeroExt hg
  let ψ : ContDiffBump (0 : E) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  obtain ⟨Mψ, hMψ⟩ := (ψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (ψ.contDiff.continuous_fderiv one_ne_zero)
  have hMψ_nn : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
  let e₀ : E := EuclideanSpace.single i₀ 1
  -- Step 1: For any `δ > 0` and bump `φ` with `φ.rOut < δ`, prove `‖Wφ(· + δ e₀)‖_{L^{1*}(H₀)} ≤ 2 ∫ ‖g‖`.
  have hshift_smooth : ∀ (δ : ℝ), 0 < δ → ∀ (φ : ContDiffBump (0 : E)), φ.rOut < δ →
      (∫⁻ x in H₀, ENNReal.ofReal ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) (x + δ • e₀)) ^
          ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        ENNReal.ofReal (2 * ∫ x : H₀, ‖g x‖ ∂ref) := by
    intro δ hδ φ hφδ
    obtain ⟨hWφ_sm, hWφ_nn, hWφ_L1, hGφ_L1, hfd⟩ := mollified_weak_gradient_eq hw hw0 hg hweak φ
    let Wφ : E → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W
    let Gφ : E → E := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G
    have hGφ_cont : Continuous Gφ :=
      φ.hasCompactSupport_normed.continuous_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hG_int.locallyIntegrable
    let u : E → ℝ := fun x ↦ Wφ (x + δ • e₀)
    have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_shift_right hWφ_sm (δ • e₀)
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ hWφ_nn (x + δ • e₀)
    have hu_fderiv : ∀ x ∈ H₀, ‖fderiv ℝ u x‖ ≤ ‖Gφ (x + δ • e₀)‖ := by
      intro x hx
      have hball : closedBall (x + δ • e₀) φ.rOut ⊆ interior H₀ := by
        intro y hy
        apply hH₀_int
        change 0 < y.ofLp i₀
        have h1 : |y.ofLp i₀ - (x + δ • e₀).ofLp i₀| ≤ φ.rOut := by
          calc |y.ofLp i₀ - (x + δ • e₀).ofLp i₀|
              = |(y - (x + δ • e₀)).ofLp i₀| := rfl
            _ ≤ ‖y - (x + δ • e₀)‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - (x + δ • e₀)) i₀
            _ = dist y (x + δ • e₀) := (dist_eq_norm _ _).symm
            _ ≤ φ.rOut := mem_closedBall.mp hy
        have hx0 : (x + δ • e₀).ofLp i₀ = x.ofLp i₀ + δ := by
          have he0 : e₀.ofLp i₀ = 1 := by change (EuclideanSpace.single i₀ (1 : ℝ) : E) i₀ = 1; simp
          change x.ofLp i₀ + δ * e₀.ofLp i₀ = x.ofLp i₀ + δ
          rw [he0, mul_one]
        have hxge : 0 ≤ x.ofLp i₀ := hx
        linarith [(abs_le.mp h1).1]
      have hdu : HasFDerivAt u (fderiv ℝ Wφ (x + δ • e₀)) x :=
        hasFDerivAt_shift_right hWφ_sm (δ • e₀) x
      rw [hdu.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [hfd (x + δ • e₀) hball v]
      exact abs_real_inner_le_norm _ v
    -- For each `R = n + 1`, reflect `vR x := ψ (R⁻¹ • x) * u x` evenly across `x₀ = 0`.
    have hR_bound : ∀ n : ℕ,
        let R : ℝ := (n : ℝ) + 1
        (∫⁻ x in H₀, ENNReal.ofReal (ψ (R⁻¹ • x) * u x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^
            (((d : ℝ) - 1) / (d : ℝ)) ≤
          ENNReal.ofReal (2 * (Mψ / R * (∫ x : H₀, w x ∂ref) + ∫ x : H₀, ‖g x‖ ∂ref)) := by
      intro n R
      have hR_pos : 0 < R := by dsimp [R]; positivity
      let vR : E → ℝ := fun x ↦ ψ (R⁻¹ • x) * u x
      have hvR_sm : ContDiff ℝ (⊤ : ℕ∞) vR := contDiff_mul_bump_rescale hu_sm R
      have hvR_nn : ∀ x, 0 ≤ vR x := fun x ↦ mul_nonneg (ψ.nonneg' _) (hu_nn x)
      let Hloc : E → ℝ := fun x ↦ (Mψ / R) * u x + ‖Gφ (x + δ • e₀)‖
      have hHloc_cont : Continuous Hloc :=
        (continuous_const.mul hu_sm.continuous).add
          (hGφ_cont.comp (continuous_id.add continuous_const)).norm
      have hHloc_nn : ∀ x, 0 ≤ Hloc x := fun x ↦
        add_nonneg (mul_nonneg (by positivity) (hu_nn x)) (norm_nonneg _)
      have hvR_fderiv : ∀ x ∈ H₀, ‖fderiv ℝ vR x‖ ≤ Hloc x := by
        intro x hx
        have hv_d := hasFDerivAt_mul_bump_rescale (ψ := ψ) hu_sm R x
        rw [hv_d.fderiv]
        have h1 : ‖ψ (R⁻¹ • x) • fderiv ℝ u x‖ ≤ ‖Gφ (x + δ • e₀)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ψ.nonneg' _)]
          calc ψ (R⁻¹ • x) * ‖fderiv ℝ u x‖
              ≤ 1 * ‖Gφ (x + δ • e₀)‖ := mul_le_mul ψ.le_one (hu_fderiv x hx) (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
        have h2 : ‖u x • ((fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E))‖ ≤
            (Mψ / R) * u x := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu_nn x)]
          have hop : ‖(fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤ Mψ / R := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
            simp only [ContinuousLinearMap.comp_apply, smul_apply,
              ContinuousLinearMap.id_apply, map_smul, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hR_pos)]
            calc R⁻¹ * ‖fderiv ℝ ψ (R⁻¹ • x) v‖
                ≤ R⁻¹ * (Mψ * ‖v‖) := mul_le_mul_of_nonneg_left
                  ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hMψ _) (norm_nonneg _)))
                  (inv_pos.mpr hR_pos).le
              _ = Mψ / R * ‖v‖ := by ring
          calc u x * ‖(fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)‖
              ≤ u x * (Mψ / R) := mul_le_mul_of_nonneg_left hop (hu_nn x)
            _ = Mψ / R * u x := mul_comm _ _
        calc ‖ψ (R⁻¹ • x) • fderiv ℝ u x +
              u x • ((fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E))‖
            ≤ ‖ψ (R⁻¹ • x) • fderiv ℝ u x‖ +
              ‖u x • ((fderiv ℝ ψ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E))‖ := norm_add_le _ _
          _ ≤ ‖Gφ (x + δ • e₀)‖ + (Mψ / R) * u x := add_le_add h1 h2
          _ = Hloc x := add_comm _ _
      -- Even reflection across `x.ofLp i₀ = 0`.
      let refl : E → E := fun x ↦ if 0 ≤ x.ofLp i₀ then x else flip0 x
      have hrefl_cont : Continuous refl := by
        have heq : refl = fun x ↦ WithLp.toLp 2 (Function.update x.ofLp i₀ |x.ofLp i₀|) := by
          funext x; ext j; dsimp [refl]
          split_ifs with hx
          · by_cases hj : j = i₀
            · subst hj; simp [abs_of_nonneg hx]
            · simp [Function.update_of_ne hj]
          · push Not at hx
            by_cases hj : j = i₀
            · subst hj; simp [flip0, abs_of_neg hx]
            · simp [flip0, Function.update_of_ne hj]
        rw [heq]
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
        by_cases hj : j = i₀
        · subst hj; simpa using (PiLp.continuous_apply 2 _ i₀).abs
        · simpa [Function.update_of_ne hj] using PiLp.continuous_apply 2 _ j
      let vTilde : E → ℝ := fun x ↦ vR (refl x)
      let HTilde : E → ℝ := fun x ↦ Hloc (refl x)
      have hvTilde_cont : Continuous vTilde := hvR_sm.continuous.comp hrefl_cont
      have hHTilde_cont : Continuous HTilde := hHloc_cont.comp hrefl_cont
      have hvTilde_nn : ∀ x, 0 ≤ vTilde x := fun x ↦ hvR_nn (refl x)
      have hvTilde_zero : ∀ x : E, 2 * R ≤ ‖x‖ → vTilde x = 0 := by
        intro x hx
        have hnorm_refl : ‖refl x‖ = ‖x‖ := by
          dsimp [refl]; split_ifs
          · rfl
          · exact flip0.norm_map x
        dsimp [vTilde, vR]
        have hdist : ψ.rOut ≤ dist (R⁻¹ • refl x) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), hnorm_refl]
          change 2 ≤ R⁻¹ * ‖x‖
          rw [← div_eq_inv_mul, le_div_iff₀ hR_pos]; linarith
        rw [ψ.zero_of_le_dist hdist, zero_mul]
      have hline : ∀ (i : Fin d) (x : E),
          ENNReal.ofReal (vTilde x) ≤
            ∫⁻ t : ℝ, ENNReal.ofReal (HTilde (WithLp.toLp 2 (Function.update x.ofLp i t))) ∂volume := by
        intro i x
        let f : ℝ → ℝ := fun t ↦ vTilde (WithLp.toLp 2 (Function.update x.ofLp i t))
        let hline_fn : ℝ → ℝ := fun t ↦ HTilde (WithLp.toLp 2 (Function.update x.ofLp i t))
        have hupd_cont : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp i t)) := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
          by_cases hj : j = i
          · subst hj; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne hj]; exact continuous_const
        have hf_cont : Continuous f := hvTilde_cont.comp hupd_cont
        let M : ℝ := -(2 * R + ‖x‖ + 1)
        have hMx : M ≤ x.ofLp i := by
          have hcoord : |x.ofLp i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
          linarith [(abs_le.mp hcoord).1]
        have hM0 : M ≤ 0 := by dsimp [M]; linarith [norm_nonneg x]
        have hfM : f M = 0 := by
          apply hvTilde_zero
          have hcoord : |M| ≤ ‖WithLp.toLp 2 (Function.update x.ofLp i M)‖ := by
            have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (Function.update x.ofLp i M)) i
            simpa [Real.norm_eq_abs] using h1
          have hMneg : M < 0 := by dsimp [M]; linarith [norm_nonneg x]
          rw [abs_of_neg hMneg] at hcoord; dsimp [M] at hcoord; linarith [norm_nonneg x]
        have hfx : f (x.ofLp i) = vTilde x := by
          dsimp [f]; congr 1; ext j; simp [Function.update_eq_self]
        rw [← abs_of_nonneg (hvTilde_nn x), ← hfx]
        have hvR_flip_sm : ContDiff ℝ (⊤ : ℕ∞) (vR ∘ flip0) :=
          contDiff_comp_linearIsometryEquiv hvR_sm flip0
        by_cases hi0 : i = i₀
        · -- Along coordinate `i₀`, split at `t₁ = t₂ = 0`.
          subst hi0
          refine piecewise_two_split_line_bound hf_cont le_rfl ?_ ?_ ?_ hMx hM0 hfM
          · intro a b hab hb0
            let f' : ℝ → ℝ := fun t ↦
              fderiv ℝ (vR ∘ flip0) (WithLp.toLp 2 (Function.update x.ofLp i₀ t)) (EuclideanSpace.single i₀ 1)
            have hf'_cont : Continuous f' :=
              ((hvR_flip_sm.continuous_fderiv (by simp)).comp hupd_cont).clm_apply
                continuous_const
            refine ⟨f', fun t ht ↦ ?_, hf'_cont.intervalIntegrable a b, fun t ht ↦ ?_⟩
            · have ht0 : t < 0 := lt_of_lt_of_le ht.2 hb0
              have hev : f =ᶠ[𝓝 t] fun s ↦ (vR ∘ flip0) (WithLp.toLp 2 (Function.update x.ofLp i₀ s)) := by
                filter_upwards [Iio_mem_nhds ht0] with s hs
                have hs' : s < 0 := hs
                simp [f, vTilde, refl, not_le.mpr hs']
              exact (hasDerivAt_update_euclidean
                (hvR_flip_sm.differentiable (by norm_num) _).hasFDerivAt).congr_of_eventuallyEq hev
            · have ht0 : t < 0 := lt_of_lt_of_le ht.2 hb0
              have hfd_comp := hasFDerivAt_comp_linearIsometryEquiv hvR_sm flip0
                (WithLp.toLp 2 (Function.update x.ofLp i₀ t))
              have hflip_mem : flip0 (WithLp.toLp 2 (Function.update x.ofLp i₀ t)) ∈ H₀ := by
                change 0 ≤ (flip0 (WithLp.toLp 2 (Function.update x.ofLp i₀ t))).ofLp i₀
                simp [flip0]; linarith
              calc ‖f' t‖
                  = ‖fderiv ℝ vR (flip0 (WithLp.toLp 2 (Function.update x.ofLp i₀ t)))
                      (flip0 (EuclideanSpace.single i₀ 1))‖ := by dsimp only [f']; rw [hfd_comp.fderiv]; rfl
                _ ≤ ‖fderiv ℝ vR (flip0 (WithLp.toLp 2 (Function.update x.ofLp i₀ t)))‖ *
                      ‖flip0 (EuclideanSpace.single i₀ 1)‖ := ContinuousLinearMap.le_opNorm _ _
                _ = ‖fderiv ℝ vR (flip0 (WithLp.toLp 2 (Function.update x.ofLp i₀ t)))‖ := by
                      rw [flip0.norm_map, norm_euclidean_single_one, mul_one]
                _ ≤ Hloc (flip0 (WithLp.toLp 2 (Function.update x.ofLp i₀ t))) := hvR_fderiv _ hflip_mem
                _ = hline_fn t := by simp [hline_fn, HTilde, refl, not_le.mpr ht0]
          · intro a b ha0 hab hb0
            have heq : a = b := le_antisymm hab (hb0.trans ha0)
            subst heq
            exact ⟨fun _ ↦ 0, fun _ ht ↦ absurd (ht.1.trans ht.2) (lt_irrefl _),
              continuous_const.intervalIntegrable _ _, fun _ ht ↦ absurd (ht.1.trans ht.2) (lt_irrefl _)⟩
          · intro a b ha0 hab
            let f' : ℝ → ℝ := fun t ↦
              fderiv ℝ vR (WithLp.toLp 2 (Function.update x.ofLp i₀ t)) (EuclideanSpace.single i₀ 1)
            have hf'_cont : Continuous f' :=
              ((hvR_sm.continuous_fderiv (by simp)).comp hupd_cont).clm_apply continuous_const
            refine ⟨f', fun t ht ↦ ?_, hf'_cont.intervalIntegrable a b, fun t ht ↦ ?_⟩
            · have ht0 : 0 < t := lt_of_le_of_lt ha0 ht.1
              have hev : f =ᶠ[𝓝 t] fun s ↦ vR (WithLp.toLp 2 (Function.update x.ofLp i₀ s)) := by
                filter_upwards [Ioi_mem_nhds ht0] with s hs
                have hs' : 0 < s := hs
                simp [f, vTilde, refl, hs'.le]
              exact (hasDerivAt_update_euclidean
                (hvR_sm.differentiable (by norm_num) _).hasFDerivAt).congr_of_eventuallyEq hev
            · have ht0 : 0 < t := lt_of_le_of_lt ha0 ht.1
              have hmem : WithLp.toLp 2 (Function.update x.ofLp i₀ t) ∈ H₀ := by
                change 0 ≤ (WithLp.toLp 2 (Function.update x.ofLp i₀ t)).ofLp i₀; simp [ht0.le]
              calc ‖f' t‖
                  ≤ ‖fderiv ℝ vR (WithLp.toLp 2 (Function.update x.ofLp i₀ t))‖ *
                      ‖(EuclideanSpace.single i₀ (1 : ℝ) : E)‖ := ContinuousLinearMap.le_opNorm _ _
                _ = ‖fderiv ℝ vR (WithLp.toLp 2 (Function.update x.ofLp i₀ t))‖ := by
                      rw [norm_euclidean_single_one, mul_one]
                _ ≤ Hloc (WithLp.toLp 2 (Function.update x.ofLp i₀ t)) := hvR_fderiv _ hmem
                _ = hline_fn t := by simp [hline_fn, HTilde, refl, ht0.le]
        · -- Along coordinate `i ≠ i₀`, coordinate `i₀` is constant along the whole line!
          have hcoord_const : ∀ t : ℝ, (WithLp.toLp 2 (Function.update x.ofLp i t)).ofLp i₀ = x.ofLp i₀ :=
            fun t ↦ by simp [Function.update_of_ne (Ne.symm hi0)]
          by_cases hx0 : 0 ≤ x.ofLp i₀
          · let f' : ℝ → ℝ := fun t ↦
              fderiv ℝ vR (WithLp.toLp 2 (Function.update x.ofLp i t)) (EuclideanSpace.single i 1)
            have hf'_cont : Continuous f' :=
              ((hvR_sm.continuous_fderiv (by simp)).comp hupd_cont).clm_apply continuous_const
            have hf_eq : f = fun t ↦ vR (WithLp.toLp 2 (Function.update x.ofLp i t)) := by
              funext t; simp [f, vTilde, refl, Function.update_of_ne (Ne.symm hi0), hx0]
            calc ENNReal.ofReal |f (x.ofLp i)|
                = ENNReal.ofReal |f (x.ofLp i) - f M| := by rw [hfM, sub_zero]
              _ ≤ ∫⁻ t in Ioo M (x.ofLp i), ENNReal.ofReal (hline_fn t) ∂volume :=
                    abs_sub_le_setLIntegral_Ioo hMx hf_cont.continuousOn
                      (fun t _ ↦ by
                        rw [hf_eq]
                        exact hasDerivAt_update_euclidean (hvR_sm.differentiable (by norm_num) _).hasFDerivAt)
                      (hf'_cont.intervalIntegrable _ _)
                      (fun t _ ↦ by
                        have hmem : WithLp.toLp 2 (Function.update x.ofLp i t) ∈ H₀ := by
                          change 0 ≤ (WithLp.toLp 2 (Function.update x.ofLp i t)).ofLp i₀
                          rw [hcoord_const t]; exact hx0
                        calc ‖f' t‖
                            ≤ ‖fderiv ℝ vR (WithLp.toLp 2 (Function.update x.ofLp i t))‖ *
                                ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ := ContinuousLinearMap.le_opNorm _ _
                          _ = ‖fderiv ℝ vR (WithLp.toLp 2 (Function.update x.ofLp i t))‖ := by
                                rw [norm_euclidean_single_one, mul_one]
                          _ ≤ Hloc (WithLp.toLp 2 (Function.update x.ofLp i t)) := hvR_fderiv _ hmem
                          _ = hline_fn t := by simp [hline_fn, HTilde, refl, Function.update_of_ne (Ne.symm hi0), hx0])
              _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (hline_fn t) ∂volume := setLIntegral_le_lintegral _ _
          · push Not at hx0
            let f' : ℝ → ℝ := fun t ↦
              fderiv ℝ (vR ∘ flip0) (WithLp.toLp 2 (Function.update x.ofLp i t)) (EuclideanSpace.single i 1)
            have hf'_cont : Continuous f' :=
              ((hvR_flip_sm.continuous_fderiv (by simp)).comp hupd_cont).clm_apply
                continuous_const
            have hf_eq : f = fun t ↦ (vR ∘ flip0) (WithLp.toLp 2 (Function.update x.ofLp i t)) := by
              funext t; simp [f, vTilde, refl, Function.update_of_ne (Ne.symm hi0), not_le.mpr hx0]
            calc ENNReal.ofReal |f (x.ofLp i)|
                = ENNReal.ofReal |f (x.ofLp i) - f M| := by rw [hfM, sub_zero]
              _ ≤ ∫⁻ t in Ioo M (x.ofLp i), ENNReal.ofReal (hline_fn t) ∂volume :=
                    abs_sub_le_setLIntegral_Ioo hMx hf_cont.continuousOn
                      (fun t _ ↦ by
                        rw [hf_eq]
                        exact hasDerivAt_update_euclidean
                          (hvR_flip_sm.differentiable (by norm_num) _).hasFDerivAt)
                      (hf'_cont.intervalIntegrable _ _)
                      (fun t _ ↦ by
                        have hfd_comp := hasFDerivAt_comp_linearIsometryEquiv hvR_sm flip0
                          (WithLp.toLp 2 (Function.update x.ofLp i t))
                        have hflip_mem : flip0 (WithLp.toLp 2 (Function.update x.ofLp i t)) ∈ H₀ := by
                          change 0 ≤ (flip0 (WithLp.toLp 2 (Function.update x.ofLp i t))).ofLp i₀
                          simp [flip0, Function.update_of_ne (Ne.symm hi0)]; linarith
                        calc ‖f' t‖
                            = ‖fderiv ℝ vR (flip0 (WithLp.toLp 2 (Function.update x.ofLp i t)))
                                (flip0 (EuclideanSpace.single i 1))‖ := by dsimp only [f']; rw [hfd_comp.fderiv]; rfl
                          _ ≤ ‖fderiv ℝ vR (flip0 (WithLp.toLp 2 (Function.update x.ofLp i t)))‖ *
                                ‖flip0 (EuclideanSpace.single i 1)‖ := ContinuousLinearMap.le_opNorm _ _
                          _ = ‖fderiv ℝ vR (flip0 (WithLp.toLp 2 (Function.update x.ofLp i t)))‖ := by
                                rw [flip0.norm_map, norm_euclidean_single_one, mul_one]
                          _ ≤ Hloc (flip0 (WithLp.toLp 2 (Function.update x.ofLp i t))) := hvR_fderiv _ hflip_mem
                          _ = hline_fn t := by simp [hline_fn, HTilde, refl, Function.update_of_ne (Ne.symm hi0), not_le.mpr hx0])
              _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (hline_fn t) ∂volume := setLIntegral_le_lintegral _ _
      have hgns := loomis_whitney_euclidean hd (hvTilde_cont.measurable.ennreal_ofReal)
        (hHTilde_cont.measurable.ennreal_ofReal) hline
      have hLHS_le : (∫⁻ x in H₀, ENNReal.ofReal (vR x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^
            (((d : ℝ) - 1) / (d : ℝ)) ≤
          (∫⁻ x, ENNReal.ofReal (vTilde x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^
            (((d : ℝ) - 1) / (d : ℝ)) := by
        refine ENNReal.rpow_le_rpow ?_ (div_pos hd1_pos hd_pos).le
        calc (∫⁻ x in H₀, ENNReal.ofReal (vR x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume)
            = ∫⁻ x in H₀, ENNReal.ofReal (vTilde x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume :=
                setLIntegral_congr_fun hH₀_closed.measurableSet fun x hx ↦ by
                  have hx' : 0 ≤ x.ofLp i₀ := hx
                  change ENNReal.ofReal (vR x) ^ _ = ENNReal.ofReal (vR (refl x)) ^ _
                  simp [refl, hx']
          _ ≤ ∫⁻ x, ENNReal.ofReal (vTilde x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume :=
                setLIntegral_le_lintegral _ _
      have hHTilde_split : ∫⁻ x, ENNReal.ofReal (HTilde x) ∂volume ≤ 2 * ∫⁻ x, ENNReal.ofReal (Hloc x) ∂volume := by
        calc ∫⁻ x, ENNReal.ofReal (HTilde x) ∂volume
            = (∫⁻ x in H₀, ENNReal.ofReal (HTilde x) ∂volume) +
              (∫⁻ x in H₀ᶜ, ENNReal.ofReal (HTilde x) ∂volume) :=
                (lintegral_add_compl _ hH₀_closed.measurableSet).symm
          _ ≤ (∫⁻ x, ENNReal.ofReal (Hloc x) ∂volume) +
              (∫⁻ x, ENNReal.ofReal (Hloc (flip0 x)) ∂volume) := by
                refine add_le_add ?_ ?_
                · calc ∫⁻ x in H₀, ENNReal.ofReal (HTilde x) ∂volume
                      = ∫⁻ x in H₀, ENNReal.ofReal (Hloc x) ∂volume :=
                        setLIntegral_congr_fun hH₀_closed.measurableSet fun x hx ↦ by
                          have hx' : 0 ≤ x.ofLp i₀ := hx
                          simp [HTilde, refl, hx']
                    _ ≤ ∫⁻ x, ENNReal.ofReal (Hloc x) ∂volume := setLIntegral_le_lintegral _ _
                · calc ∫⁻ x in H₀ᶜ, ENNReal.ofReal (HTilde x) ∂volume
                      = ∫⁻ x in H₀ᶜ, ENNReal.ofReal (Hloc (flip0 x)) ∂volume :=
                        setLIntegral_congr_fun hH₀_closed.measurableSet.compl fun x hx ↦ by
                          have hx' : ¬ 0 ≤ x.ofLp i₀ := hx
                          simp [HTilde, refl, hx']
                    _ ≤ ∫⁻ x, ENNReal.ofReal (Hloc (flip0 x)) ∂volume := setLIntegral_le_lintegral _ _
          _ = 2 * ∫⁻ x, ENNReal.ofReal (Hloc x) ∂volume := by
                rw [hflip0_mp.lintegral_comp (hHloc_cont.measurable.ennreal_ofReal), two_mul]
      have hHloc_le : ∫⁻ x, ENNReal.ofReal (Hloc x) ∂volume ≤
          ENNReal.ofReal (Mψ / R * (∫ x : H₀, w x ∂ref) + ∫ x : H₀, ‖g x‖ ∂ref) := by
        calc ∫⁻ x, ENNReal.ofReal (Hloc x) ∂volume
            = ENNReal.ofReal (Mψ / R) * (∫⁻ x, ENNReal.ofReal (Wφ (x + δ • e₀)) ∂volume) +
              ∫⁻ x, ENNReal.ofReal ‖Gφ (x + δ • e₀)‖ ∂volume := by
                have h1 : ∀ x, ENNReal.ofReal (Hloc x) =
                    ENNReal.ofReal (Mψ / R) * ENNReal.ofReal (Wφ (x + δ • e₀)) +
                      ENNReal.ofReal ‖Gφ (x + δ • e₀)‖ := fun x ↦ by
                  dsimp [Hloc, u]
                  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (hWφ_nn _)) (norm_nonneg _),
                    ENNReal.ofReal_mul (by positivity)]
                simp_rw [h1]
                rw [lintegral_add_left ((hu_sm.continuous.measurable.ennreal_ofReal).const_mul _),
                  lintegral_const_mul _ hu_sm.continuous.measurable.ennreal_ofReal]
          _ = ENNReal.ofReal (Mψ / R) * (∫⁻ x, ENNReal.ofReal (Wφ x) ∂volume) +
              ∫⁻ x, ENNReal.ofReal ‖Gφ x‖ ∂volume := by
                rw [lintegral_add_right_eq_self (fun z ↦ ENNReal.ofReal (Wφ z)) (δ • e₀),
                  lintegral_add_right_eq_self (fun z ↦ ENNReal.ofReal ‖Gφ z‖) (δ • e₀)]
          _ ≤ ENNReal.ofReal (Mψ / R) * ENNReal.ofReal (∫ x : H₀, w x ∂ref) +
              ENNReal.ofReal (∫ x : H₀, ‖g x‖ ∂ref) :=
                add_le_add (mul_le_mul' le_rfl hWφ_L1) hGφ_L1
          _ = ENNReal.ofReal (Mψ / R * (∫ x : H₀, w x ∂ref) + ∫ x : H₀, ‖g x‖ ∂ref) := by
                rw [← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_add (mul_nonneg (by positivity) (integral_nonneg hw0))
                    (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc (∫⁻ x in H₀, ENNReal.ofReal (vR x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^
              (((d : ℝ) - 1) / (d : ℝ))
          ≤ ∫⁻ x, ENNReal.ofReal (HTilde x) ∂volume := hLHS_le.trans hgns
        _ ≤ 2 * ENNReal.ofReal (Mψ / R * (∫ x : H₀, w x ∂ref) + ∫ x : H₀, ‖g x‖ ∂ref) :=
              hHTilde_split.trans (mul_le_mul' le_rfl hHloc_le)
        _ = ENNReal.ofReal (2 * (Mψ / R * (∫ x : H₀, w x ∂ref) + ∫ x : H₀, ‖g x‖ ∂ref)) := by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    -- Pass `R = n + 1 → ∞` via Fatou.
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (2 * (Mψ / ((n : ℝ) + 1) * (∫ x : H₀, w x ∂ref) + ∫ x : H₀, ‖g x‖ ∂ref)))
        atTop (𝓝 (ENNReal.ofReal (2 * ∫ x : H₀, ‖g x‖ ∂ref))) := by
      have hdiv : Tendsto (fun n : ℕ ↦ Mψ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := Mψ)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      have h0 := ((hdiv.mul_const (∫ x : H₀, w x ∂ref)).add
        (tendsto_const_nhds (x := ∫ x : H₀, ‖g x‖ ∂ref))).const_mul (2 : ℝ)
      simp only [zero_mul, zero_add] at h0
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    have hfatou : ∫⁻ x in H₀, ENNReal.ofReal (u x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume ≤
        liminf (fun n : ℕ ↦ ∫⁻ x in H₀,
          ENNReal.ofReal (ψ ((((n : ℝ) + 1)⁻¹) • x) * u x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) atTop := by
      have hpt : ∀ x : E, Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (ψ ((((n : ℝ) + 1)⁻¹) • x) * u x) ^ ((d : ℝ) / ((d : ℝ) - 1)))
          atTop (𝓝 (ENNReal.ofReal (u x) ^ ((d : ℝ) / ((d : ℝ) - 1)))) := by
        intro x
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
        have hle : ‖x‖ ≤ (n : ℝ) + 1 := (Nat.le_ceil ‖x‖).trans (by exact_mod_cast (hn.trans (Nat.le_succ n)))
        have hball : (((n : ℝ) + 1)⁻¹ • x) ∈ closedBall (0 : E) ψ.rIn := by
          rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))]
          change ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
          rw [← div_eq_inv_mul, div_le_one (by positivity)]
          exact hle
        rw [ψ.one_of_mem_closedBall hball, one_mul]
      have heq : (fun x ↦ ENNReal.ofReal (u x) ^ ((d : ℝ) / ((d : ℝ) - 1))) =
          fun x ↦ liminf (fun n : ℕ ↦
            ENNReal.ofReal (ψ ((((n : ℝ) + 1)⁻¹) • x) * u x) ^ ((d : ℝ) / ((d : ℝ) - 1))) atTop :=
        funext fun x ↦ (hpt x).liminf_eq.symm
      rw [heq]
      exact lintegral_liminf_le fun n ↦
        ((contDiff_mul_bump_rescale (ψ := ψ) hu_sm ((n : ℝ) + 1)).continuous.measurable.ennreal_ofReal).pow_const _
    have hpow_lim : Tendsto (fun n : ℕ ↦
        (ENNReal.ofReal (2 * (Mψ / ((n : ℝ) + 1) * (∫ x : H₀, w x ∂ref) + ∫ x : H₀, ‖g x‖ ∂ref))) ^
          ((d : ℝ) / ((d : ℝ) - 1)))
        atTop (𝓝 (ENNReal.ofReal (2 * ∫ x : H₀, ‖g x‖ ∂ref) ^ ((d : ℝ) / ((d : ℝ) - 1)))) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp hlim_rhs
    have hliminf_le : liminf (fun n : ℕ ↦ ∫⁻ x in H₀,
        ENNReal.ofReal (ψ ((((n : ℝ) + 1)⁻¹) • x) * u x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) atTop ≤
        ENNReal.ofReal (2 * ∫ x : H₀, ‖g x‖ ∂ref) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
      rw [← hpow_lim.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      have h1 := ENNReal.rpow_le_rpow (hR_bound n) (div_pos hd_pos hd1_pos).le
      rwa [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd_pos.ne', div_self hd1_pos.ne', ENNReal.rpow_one] at h1
    have hres := ENNReal.rpow_le_rpow (hfatou.trans hliminf_le) (div_pos hd1_pos hd_pos).le
    rwa [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd1_pos.ne', div_self hd_pos.ne', ENNReal.rpow_one] at hres
  -- Step 2: For any `δ > 0`, let `φ n` shrink to 0, then translate back to `{y | δ ≤ y i₀}`.
  have hshift_W : ∀ (δ : ℝ), 0 < δ →
      ∫⁻ y in {y : E | δ ≤ y.ofLp i₀}, ENNReal.ofReal (W y) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume ≤
        ENNReal.ofReal (2 * ∫ x : H₀, ‖g x‖ ∂ref) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
    intro δ hδ
    let φ (n : ℕ) : ContDiffBump (0 : E) :=
      { rIn := δ / (4 * ((n : ℝ) + 1))
        rOut := δ / (2 * ((n : ℝ) + 1))
        rIn_pos := by positivity
        rIn_lt_rOut := by
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith }
    have hφ_lim : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) := by
      have : (fun n : ℕ ↦ (φ n).rOut) = fun n : ℕ ↦ (δ / 2) * (1 / ((n : ℝ) + 1)) := by
        funext n; dsimp [φ]; rw [mul_one_div, div_div]
      rw [this]; simpa using (tendsto_const_nhds (x := δ / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have hφ_ratio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
      Eventually.of_forall fun n ↦ by dsimp [φ]; field_simp; linarith
    have hφ_lt : ∀ n : ℕ, (φ n).rOut < δ := fun n ↦ by
      dsimp [φ]; rw [div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hconv_ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := (volume : Measure E)) (g := W) (K := 2) hφ_lim hφ_ratio hW_int.locallyIntegrable
    have hconv_shift : ∀ᵐ x ∂(volume.restrict H₀),
        Tendsto (fun n ↦ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) (x + δ • e₀))
          atTop (𝓝 (W (x + δ • e₀))) := by
      refine ae_restrict_of_ae ?_
      have hmp := measurePreserving_add_right (volume : Measure E) (δ • e₀)
      exact hmp.quasiMeasurePreserving.ae hconv_ae
    have hfatou : ∫⁻ x in H₀, ENNReal.ofReal (W (x + δ • e₀)) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume ≤
        ENNReal.ofReal (2 * ∫ x : H₀, ‖g x‖ ∂ref) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
      have hlim_ae : ∀ᵐ x ∂(volume.restrict H₀),
          ENNReal.ofReal (W (x + δ • e₀)) ^ ((d : ℝ) / ((d : ℝ) - 1)) =
          liminf (fun n : ℕ ↦ ENNReal.ofReal
            (((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) (x + δ • e₀)) ^
              ((d : ℝ) / ((d : ℝ) - 1))) atTop := by
        filter_upwards [hconv_shift] with x hx
        exact ((ENNReal.continuous_rpow_const.tendsto _).comp
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx)).liminf_eq.symm
      rw [lintegral_congr_ae hlim_ae]
      refine (lintegral_liminf_le fun n ↦ ?_).trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
      · exact ((((φ n).hasCompactSupport_normed.continuous_convolution_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).continuous_normed hW_int.locallyIntegrable).comp
            (continuous_id.add continuous_const)).measurable.ennreal_ofReal).pow_const _
      · obtain ⟨n, hn⟩ := hb.exists
        have h1 := ENNReal.rpow_le_rpow (hshift_smooth δ hδ (φ n) (hφ_lt n)) (div_pos hd_pos hd1_pos).le
        rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd_pos.ne', div_self hd1_pos.ne', ENNReal.rpow_one] at h1
        exact hn.trans h1
    -- Change of variable `y = x + δ • e₀` maps `H₀` to `{y | δ ≤ y i₀}`.
    have htrans_eq : ∫⁻ y in {y : E | δ ≤ y.ofLp i₀}, ENNReal.ofReal (W y) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume =
        ∫⁻ x in H₀, ENNReal.ofReal (W (x + δ • e₀)) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume := by
      have hmp := measurePreserving_add_right (volume : Measure E) (δ • e₀)
      have hset : (fun x : E ↦ x + δ • e₀) ⁻¹' {y : E | δ ≤ y.ofLp i₀} = H₀ := by
        have he0 : e₀.ofLp i₀ = 1 := by change (EuclideanSpace.single i₀ (1 : ℝ) : E) i₀ = 1; simp
        ext x
        change δ ≤ x.ofLp i₀ + δ * e₀.ofLp i₀ ↔ 0 ≤ x.ofLp i₀
        rw [he0, mul_one]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hmeas_set : MeasurableSet {y : E | δ ≤ y.ofLp i₀} :=
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i₀)).measurableSet
      rw [← lintegral_indicator hmeas_set, ← lintegral_indicator hH₀_closed.measurableSet,
        ← hmp.lintegral_comp_emb (measurableEmbedding_addRight (δ • e₀))]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ H₀
      · have hx' : x + δ • e₀ ∈ {y : E | δ ≤ y.ofLp i₀} := by rwa [← hset] at hx
        simp [indicator_of_mem hx, indicator_of_mem hx']
      · have hx' : x + δ • e₀ ∉ {y : E | δ ≤ y.ofLp i₀} := by rwa [← hset] at hx
        simp [indicator_of_notMem hx, indicator_of_notMem hx']
    rwa [htrans_eq]
  -- Step 3: Let `δ_n = 1 / (n + 1) ↓ 0` via monotone convergence, and use `volume {x | x i₀ = 0} = 0`.
  have hzero_null : volume {y : E | y.ofLp i₀ = 0} = 0 := by
    have hsub : {y : E | y.ofLp i₀ = 0} ⊆ frontier H₀ := by
      intro y hy
      have hy0 : y.ofLp i₀ = 0 := hy
      rw [frontier, hH₀_closed.closure_eq]
      refine ⟨by change 0 ≤ y.ofLp i₀; linarith, fun hint ↦ ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hint
      have hmem : y - (r / 2) • e₀ ∈ H₀ :=
        interior_subset (hball (by
          rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_euclidean_single_one, mul_one]
          linarith))
      have he0 : e₀.ofLp i₀ = 1 := by change (EuclideanSpace.single i₀ (1 : ℝ) : E) i₀ = 1; simp
      change 0 ≤ y.ofLp i₀ - (r / 2) * e₀.ofLp i₀ at hmem
      rw [he0, mul_one] at hmem
      linarith
    have hcH : Convex ℝ H₀ := fun x hx y hy a b ha hb _ ↦ by
      change 0 ≤ a * x.ofLp i₀ + b * y.ofLp i₀
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    exact measure_mono_null hsub (hcH.addHaar_frontier volume)
  have hpos_eq : ∫⁻ y in H₀, ENNReal.ofReal (W y) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume =
      ∫⁻ y in {y : E | 0 < y.ofLp i₀}, ENNReal.ofReal (W y) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume := by
    refine setLIntegral_congr ?_
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun y hy ↦ ?_) hzero_null
      have h1 : 0 ≤ y.ofLp i₀ := hy.1
      have h2 : ¬ 0 < y.ofLp i₀ := hy.2
      exact le_antisymm (le_of_not_gt h2) h1
    · refine measure_mono_null (fun y hy ↦ ?_) (by simp : volume (∅ : Set E) = 0)
      have h2 : ¬ 0 ≤ y.ofLp i₀ := hy.2
      exact absurd (le_of_lt hy.1) h2
  have hW_meas_ae : AEMeasurable (fun y : E ↦ ENNReal.ofReal (W y) ^ ((d : ℝ) / ((d : ℝ) - 1))) volume :=
    hW_int.aemeasurable.ennreal_ofReal.pow_const _
  let fW : E → ℝ≥0∞ := hW_meas_ae.mk _
  have hfW_meas : Measurable fW := hW_meas_ae.measurable_mk
  have hfW_ae : (fun y : E ↦ ENNReal.ofReal (W y) ^ ((d : ℝ) / ((d : ℝ) - 1))) =ᵐ[volume] fW :=
    hW_meas_ae.ae_eq_mk
  have hmono_sup : (∫⁻ y in {y : E | 0 < y.ofLp i₀}, ENNReal.ofReal (W y) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ≤
      ENNReal.ofReal (2 * ∫ x : H₀, ‖g x‖ ∂ref) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
    rw [setLIntegral_congr_fun_ae (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀)).measurableSet
      (hfW_ae.mono fun _ hx _ ↦ hx),
      ← lintegral_indicator (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀)).measurableSet]
    have hsup : ({y : E | 0 < y.ofLp i₀}).indicator fW =
        fun y ↦ ⨆ n : ℕ, ({y : E | 1 / ((n : ℝ) + 1) ≤ y.ofLp i₀}).indicator fW y := by
      funext y
      by_cases hy : y ∈ {y : E | 0 < y.ofLp i₀}
      · rw [indicator_of_mem hy]
        apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < y.ofLp i₀ from hy)
          exact le_iSup_of_le n (by rw [indicator_of_mem (show y ∈ {y : E | 1 / ((n : ℝ) + 1) ≤ y.ofLp i₀} from hn.le)])
        · refine iSup_le fun n ↦ ?_
          by_cases hyn : y ∈ {y : E | 1 / ((n : ℝ) + 1) ≤ y.ofLp i₀}
          · rw [indicator_of_mem hyn]
          · rw [indicator_of_notMem hyn]; exact bot_le
      · rw [indicator_of_notMem hy]
        symm
        refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
        have hnot : y ∉ {y : E | 1 / ((n : ℝ) + 1) ≤ y.ofLp i₀} := fun hle ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hhy : ¬ 0 < y.ofLp i₀ := hy
          have hle' : 1 / ((n : ℝ) + 1) ≤ y.ofLp i₀ := hle
          linarith [le_of_not_gt hhy]
        rw [indicator_of_notMem hnot]
    rw [hsup, lintegral_iSup]
    · refine iSup_le fun n ↦ ?_
      have hmeas_n : MeasurableSet {y : E | 1 / ((n : ℝ) + 1) ≤ y.ofLp i₀} :=
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i₀)).measurableSet
      rw [lintegral_indicator hmeas_n,
        ← setLIntegral_congr_fun_ae hmeas_n (hfW_ae.mono fun _ hx _ ↦ hx)]
      exact hshift_W (1 / ((n : ℝ) + 1)) (by positivity)
    · intro n
      exact hfW_meas.indicator (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i₀)).measurableSet
    · intro m n hmn y
      dsimp only
      by_cases hym : y ∈ {y : E | 1 / ((m : ℝ) + 1) ≤ y.ofLp i₀}
      · have hyn : y ∈ {y : E | 1 / ((n : ℝ) + 1) ≤ y.ofLp i₀} :=
          (one_div_le_one_div_of_le (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
            (show (m : ℝ) + 1 ≤ (n : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hmn 1)).trans
            (show 1 / ((m : ℝ) + 1) ≤ y.ofLp i₀ from hym)
        rw [indicator_of_mem hym, indicator_of_mem hyn]
      · rw [indicator_of_notMem hym]; exact bot_le
  have hres := ENNReal.rpow_le_rpow (hpos_eq.le.trans hmono_sup) (div_pos hd1_pos hd_pos).le
  rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd1_pos.ne', div_self hd_pos.ne', ENNReal.rpow_one] at hres
  rw [zero_mul, add_zero]
  exact eLpNorm_sobolev_le_of_lintegral hd hw hw0 hres

/-- **Closed half-space `Ω = {x : V | a ≤ ⟪ν, x⟫}` (`ν ≠ 0`) in any positive-dimensional real inner
product space `V`:** unconditional homogeneous `HasClosedDomainSobolev` with `κ = 0`. -/
theorem hasClosedDomainSobolev_halfSpace {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (m : Measure V) [m.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ V)
    {ν : V} (hν : ν ≠ 0) (a : ℝ) :
    let Ω : Set V := {x | a ≤ ⟪ν, x⟫}
    ∃ CS : ℝ, 0 < CS ∧ HasClosedDomainSobolev (m.comap (Subtype.val : Ω → V)) (Module.finrank ℝ V) CS 0 := by
  intro Ω
  have hΩ_closed : IsClosed Ω := isClosed_le continuous_const (continuous_const.inner continuous_id)
  rcases eq_or_lt_of_le hd with hd1 | hd2
  · have h1 : Module.finrank ℝ V = 1 := hd1.symm
    have hc : Convex ℝ Ω := fun x hx y hy s t hs ht hst ↦ by
      change a ≤ ⟪ν, s • x + t • y⟫
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a = s * a + t * a := by rw [← add_mul, hst, one_mul]
        _ ≤ s * ⟪ν, x⟫ + t * ⟪ν, y⟫ := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
    have hi : (interior Ω).Nonempty := by
      let x₀ : V := ((a + 1) / ‖ν‖ ^ 2) • ν
      have hx₀ : a < ⟪ν, x₀⟫ := by
        dsimp [x₀]; rw [inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν))]
        linarith
      have hopen : IsOpen {x : V | a < ⟪ν, x⟫} :=
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
      exact ⟨x₀, interior_maximal (fun x (h : a < ⟪ν, x⟫) ↦ (le_of_lt h : a ≤ ⟪ν, x⟫)) hopen hx₀⟩
    have hunb : ¬ Bornology.IsBounded Ω := by
      intro hbdd
      obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : V)
      let t : ℝ := max ((|a| + 1) / ‖ν‖ ^ 2) ((|C| + 1) / ‖ν‖)
      have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (by positivity) (norm_pos_iff.mpr hν)) (le_max_right _ _)
      have hmem : t • ν ∈ Ω := by
        change a ≤ ⟪ν, t • ν⟫
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        have h1 : (|a| + 1) / ‖ν‖ ^ 2 ≤ t := le_max_left _ _
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ν‖)
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν))] at h2
        linarith [le_abs_self a]
      have hleC := hC hmem
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at hleC
      have h1 : (|C| + 1) / ‖ν‖ ≤ t := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg ν)
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hν)] at h2
      linarith [le_abs_self C]
    have hsob := hasClosedDomainSobolev_dim_one_unbounded m h1 hc hi hunb
    rw [h1]
    exact ⟨(Measure.addHaarScalarFactor m (volume : Measure V) : ℝ)⁻¹,
      inv_pos.mpr (NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume)),
      hsob⟩
  · let d := Module.finrank ℝ V
    have hd2' : 2 ≤ d := hd2
    let i₀ : Fin d := ⟨0, by omega⟩
    let u₀ : V := (‖ν‖⁻¹) • ν
    have hu₀_norm : ‖u₀‖ = 1 := by
      dsimp [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hν)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hν)]
    -- Translate `Ω` by `x₀ := (a / ‖ν‖^2) • ν` so the hyperplane passes through `0`.
    let x₀ : V := (a / ‖ν‖ ^ 2) • ν
    have hx₀_inner : ⟪ν, x₀⟫ = a := by
      dsimp [x₀]; rw [inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν))]
    have htrans_img : (fun x : V ↦ x - x₀) '' Ω = {y : V | 0 ≤ ⟪u₀, y⟫} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change 0 ≤ ⟪u₀, x - x₀⟫
        dsimp [u₀]
        rw [real_inner_smul_left, inner_sub_right, hx₀_inner]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg ν)) (sub_nonneg.mpr hx)
      · intro hy
        refine ⟨y + x₀, ?_, add_sub_cancel_right y x₀⟩
        change a ≤ ⟪ν, y + x₀⟫
        rw [inner_add_right, hx₀_inner]
        have h1 : 0 ≤ ⟪u₀, y⟫ := hy
        dsimp [u₀] at h1
        rw [real_inner_smul_left] at h1
        have h2 : 0 ≤ ⟪ν, y⟫ := nonneg_of_mul_nonneg_right h1 (inv_pos.mpr (norm_pos_iff.mpr hν))
        linarith
    -- Build an orthonormal basis of `V` whose `0`-th vector is `u₀`.
    let S : Submodule ℝ V := Submodule.span ℝ {u₀}
    let bPerp := stdOrthonormalBasis ℝ (Sᗮ)
    have hcard_perp : Module.finrank ℝ (Sᗮ) = d - 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal S
      have hS : Module.finrank ℝ S = 1 := finrank_span_singleton (by
        intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm)
      omega
    let bPerpFin : OrthonormalBasis (Fin (d - 1)) ℝ (Sᗮ) :=
      bPerp.reindex (finCongr hcard_perp)
    let v : Fin d → V := fun j ↦
      if hj : j.val = 0 then u₀ else (bPerpFin ⟨j.val - 1, by omega⟩ : V)
    have hv_ortho : Orthonormal ℝ v := by
      refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
      · dsimp [v]; split_ifs
        · exact hu₀_norm
        · exact bPerpFin.orthonormal.1 _
      · dsimp [v]; split_ifs with hj hk
        · exact absurd (Fin.ext (hj.trans hk.symm)) hjk
        · have hmem := (bPerpFin ⟨k.val - 1, by omega⟩).2
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
          simpa [real_inner_comm] using hmem
        · have hmem := (bPerpFin ⟨j.val - 1, by omega⟩).2
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
          exact hmem
        · have hne : (⟨j.val - 1, by omega⟩ : Fin (d - 1)) ≠ ⟨k.val - 1, by omega⟩ := by
            intro h; apply hjk; ext; have := congrArg Fin.val h; dsimp at this; omega
          exact bPerpFin.orthonormal.2 hne
    let b : OrthonormalBasis (Fin d) ℝ V :=
      OrthonormalBasis.mkOfOrthogonalEqBot hv_ortho (by
        rw [Submodule.eq_bot_iff]
        intro z hz
        rw [Submodule.mem_orthogonal] at hz
        have hzu0 : z ∈ Sᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          exact hz u₀ (Submodule.subset_span ⟨i₀, by simp [v, i₀]⟩)
        have hperp_all : ∀ k : Fin (d - 1), ⟪(bPerpFin k : V), z⟫ = 0 := fun k ↦ by
          let j : Fin d := ⟨k.val + 1, by omega⟩
          have hj : v j = (bPerpFin k : V) := by
            dsimp [v, j]
          rw [← hj]
          exact hz (v j) (Submodule.subset_span ⟨j, rfl⟩)
        have hz_zero : (⟨z, hzu0⟩ : Sᗮ) = 0 := by
          rw [← bPerpFin.sum_repr ⟨z, hzu0⟩]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [bPerpFin.repr_apply_apply]
          change ⟪(bPerpFin k : V), z⟫ • bPerpFin k = 0
          rw [hperp_all k, zero_smul]
        exact congrArg Subtype.val hz_zero)
    let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := b.repr
    have he0 : ∀ y : V, (e y).ofLp i₀ = ⟪u₀, y⟫ := fun y ↦ by
      change b.repr y i₀ = ⟪u₀, y⟫
      rw [b.repr_apply_apply]
      have hbi0 : b i₀ = u₀ := by simp [b, v, i₀]
      rw [hbi0]
    have himg : e '' {y : V | 0 ≤ ⟪u₀, y⟫} = {z : EuclideanSpace ℝ (Fin d) | 0 ≤ z.ofLp i₀} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩; change 0 ≤ (e y).ofLp i₀; rw [he0 y]; exact hy
      · intro hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        change 0 ≤ ⟪u₀, e.symm z⟫
        rw [← he0 (e.symm z), e.apply_symm_apply]
        exact hz
    have hvol_trans : HasClosedDomainSobolev
        ((volume : Measure V).comap (Subtype.val : ((fun x : V ↦ x - x₀) '' Ω) → V)) d 2 0 := by
      have : IsClosed ((fun x : V ↦ x - x₀) '' Ω) :=
        (Homeomorph.subRight x₀).isClosedMap Ω hΩ_closed
      refine hasClosedDomainSobolev_of_linearIsometryEquiv e ?_
      rw [htrans_img, himg]
      exact hasClosedDomainSobolev_euclidean_halfSpace hd2'
    have hvol : HasClosedDomainSobolev ((volume : Measure V).comap (Subtype.val : Ω → V)) d 2 0 :=
      hasClosedDomainSobolev_of_translation x₀ hvol_trans
    have hm_sob := hasClosedDomainSobolev_of_volume m hd (by norm_num : (0 : ℝ) ≤ 2) hvol
    exact ⟨2 * (Measure.addHaarScalarFactor m (volume : Measure V) : ℝ) ^ (-(1 / (d : ℝ))),
      mul_pos zero_lt_two (Real.rpow_pos_of_pos
        (NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume)) _),
      hm_sob⟩

end GeometricSobolevHigherDim

end EVIPaper.Sec8
