module

public import CurvatureSign.GraphCones.TwoPageEnergy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourth-vertex interpolation on the full tetrahedral cone

The original circle has circumference 3l. The three added edges all end at
vertex 3. A single height there gives three linear planar extensions whose
inward derivatives satisfy the bounds of Theorem `t:taylor` (Section `s:tetra`).

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone TetrahedralCycle

structure TaylorPotential where
  l : ℝ
  obtuse : π/2 < l
  short : l < 2*π/3

namespace TaylorPotential

variable (E : TaylorPotential)

theorem pos : 0 < E.l := (half_pos pi_pos).trans E.obtuse
theorem lt_pi : E.l < π := by linarith only [E.short,pi_pos]
theorem sin_pos : 0 < sin E.l := sin_pos_of_pos_of_lt_pi E.pos E.lt_pi
theorem cos_neg : cos E.l < 0 := cos_neg_of_pi_div_two_lt_of_lt E.obtuse (by linarith only [E.lt_pi,pi_pos])

noncomputable abbrev book := cycleBook E.obtuse E.short
abbrev G := TetrahedralCycle.G E.pos
abbrev Cone := PhysicalCone E.G.Point
noncomputable abbrev circleValue (u : AddCircle (3*E.l)) := E.book.cycleProfile (E.l/2) u
noncomputable abbrev oldValue (u : E.G.Point) := E.circleValue (phase E.pos u)
noncomputable abbrev g (v : Fin 4) := E.oldValue (.vertex v)
noncomputable abbrev η := (π-E.book.β)/3

theorem eta_pos : 0 < E.η := by unfold η; linarith only [E.book.short]
theorem eta_lt : E.η < E.l := by change (π-3*E.l/2)/3 < E.l; linarith only [E.obtuse,pi_pos]
theorem min_sin_pos : 0 < min (sin E.η) (sin E.l) :=
  lt_min (sin_pos_of_pos_of_lt_pi E.eta_pos (E.eta_lt.trans E.lt_pi)) E.sin_pos

noncomputable def slopeBound := max (2*E.book.C*E.l/sin E.l) (2*E.book.C/min (sin E.η) (sin E.l))
noncomputable def H := max (E.book.C/(-cos E.l)) (E.book.C+E.slopeBound*sin E.l)
noncomputable def slope (i : Fin 4) := (E.H-E.g i*cos E.l)/sin E.l
noncomputable def addedValue (i : Fin 4) (s : ℝ) := E.g i*cos s + E.slope i*sin s

theorem old_bound (u : E.G.Point) : |E.oldValue u| ≤ E.book.C := E.book.cycleProfile_bound _ _

theorem old_lip (u v : E.G.Point) : |E.oldValue u-E.oldValue v| ≤ E.book.C*dist u v :=
  (E.book.cycleProfile_lip _ _ _).trans (mul_le_mul_of_nonneg_left (phase_nonexpansive E.pos u v)
    (by linarith only [E.book.two_le_C]))

theorem H_pos : 0 < E.H :=
  (div_pos (by linarith only [E.book.two_le_C]) (neg_pos.mpr E.cos_neg)).trans_le (le_max_left _ _)

theorem H_cos : E.book.C ≤ E.H*|cos E.l| := by
  rw [abs_of_neg E.cos_neg]
  exact (div_le_iff₀ (neg_pos.mpr E.cos_neg)).mp (le_max_left _ _)

private theorem g_cos_bound (i : Fin 4) : |E.g i*cos E.l| ≤ E.book.C := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩)).trans
    (E.old_bound (.vertex i))

theorem slope_sin (i : Fin 4) : E.slope i*sin E.l = E.H-E.g i*cos E.l :=
  div_mul_cancel₀ _ E.sin_pos.ne'

theorem slope_ge (i : Fin 4) : E.slopeBound ≤ E.slope i := by
  apply (le_div_iff₀ E.sin_pos).mpr
  have hg := (le_abs_self _).trans (E.g_cos_bound i)
  have hH : E.book.C+E.slopeBound*sin E.l ≤ E.H := le_max_right _ _
  linarith only [hg,hH]

theorem slope_bounds (i : Fin 4) : 2*E.book.C*E.l/sin E.l ≤ E.slope i ∧
    2*E.book.C/min (sin E.η) (sin E.l) ≤ E.slope i :=
  ⟨(le_max_left _ _).trans (E.slope_ge i),(le_max_right _ _).trans (E.slope_ge i)⟩

theorem slope_pos (i : Fin 4) : 0 < E.slope i :=
  (div_pos (mul_pos (mul_pos (by norm_num) (by linarith only [E.book.two_le_C])) E.pos) E.sin_pos).trans_le
    (E.slope_bounds i).1

theorem slope_le (i : Fin 4) : E.slope i ≤ (E.H+E.book.C)/sin E.l := by
  apply div_le_div_of_nonneg_right _ E.sin_pos.le
  linarith only [(abs_le.mp (E.g_cos_bound i)).1]

theorem added_end (i : Fin 4) : E.addedValue i E.l = E.H := by
  unfold addedValue
  rw [E.slope_sin]
  ring

noncomputable def vertexValue (v : Fin 4) : ℝ := if v = 3 then E.H else E.g v

noncomputable def profile : E.G.Point → ℝ
  | .vertex v => E.vertexValue v
  | .inside e s => if e.val.2 = 3 then E.addedValue e.val.1 s else E.oldValue (.inside e s)

noncomputable def energy : E.Cone → ℝ := homogeneousExtension E.profile

theorem profile_site (e : TetrahedralEdge) {s : ℝ} (hs : s ∈ Icc 0 E.l) :
    E.profile (E.G.site e s) =
      if e.val.2 = 3 then E.addedValue e.val.1 s else E.oldValue (E.G.site e s) := by
  have hleft : e.val.1 ≠ 3 := by
    have h := e.property
    intro he
    rw [he] at h
    have hv := e.val.2.isLt
    change (3:ℕ) < e.val.2.val at h
    omega
  rcases hs.1.eq_or_lt with rfl | hs₀
  · rw [show E.G.site e 0 = .vertex e.val.1 from E.G.site_zero e]
    change (if e.val.1 = 3 then _ else _) = _
    rw [ite_eq_right hleft]
    by_cases h : e.val.2 = 3 <;> simp [h,addedValue,g]
  rcases hs.2.eq_or_lt with rfl | hs₁
  · rw [show E.G.site e E.l = .vertex e.val.2 from E.G.site_end e]
    by_cases h : e.val.2 = 3 <;> simp [profile,vertexValue,h,E.added_end]
  · rw [E.G.site_inside e ⟨s,hs₀,hs₁⟩]
    rfl

theorem profile_embedding (u : AddCircle (3*E.l)) : E.profile (embedding E.pos u) = E.circleValue u := by
  have h : embedding E.pos u ∈ range (embedding E.pos) := ⟨u,rfl⟩
  rw [embedding_range] at h
  have onEdge (e : TetrahedralEdge) (he : e.val.2 ≠ 3) (hu : embedding E.pos u ∈ (E.G.linkEdge e).points) :
      E.profile (embedding E.pos u) = E.circleValue u := by
    obtain ⟨s,hs,hh⟩ := hu
    change E.G.site e s = _ at hh
    rw [← hh,E.profile_site e hs,ite_eq_right he,hh]
    exact congrArg E.circleValue (phase_embedding E.pos u)
  rcases h with (h|h)|h
  · exact onEdge e01 (by decide) h
  · exact onEdge e12 (by decide) h
  · exact onEdge e02 (by decide) h

theorem energy_agrees (z : PhysicalCone (AddCircle (3*E.l))) :
    E.energy (coneLift (embedding E.pos) z) = triangleEnergy E.obtuse E.short z := by
  let o : AddCircle (3*E.l) := 0
  have hr := radius_nonneg z
  rw [← rayPoint_coords o z,coneLift_ray _ _ hr,energy,homogeneousExtension_ray _ _ hr,E.profile_embedding,
    triangleEnergy,E.book.cycleEnergy_ray _ _ _ hr]

theorem sin_chord {s : ℝ} (hs : s ∈ Icc 0 E.l) : s/E.l * sin E.l ≤ sin s := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩ ⟨E.pos.le,E.lt_pi.le⟩
    (sub_nonneg.mpr ((div_le_one E.pos).mpr hs.2)) (div_nonneg hs.1 E.pos.le) (by ring)
  simpa only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ E.pos.ne',sin_zero] using h

theorem added_lower (i : Fin 4) {s : ℝ} (hs : s ∈ Icc 0 E.l) :
    E.g i+E.book.C*s ≤ E.addedValue i s := by
  have hc : 0 ≤ E.book.C := by linarith only [E.book.two_le_C]
  have hcos : 1-cos s ≤ s := by
    have hh := abs_cos_sub_cos_le 0 s
    rw [cos_zero,zero_sub,abs_neg,abs_of_nonneg hs.1,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))] at hh
    exact hh
  have hg : E.g i*(1-cos s) ≤ E.book.C*s := (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (E.old_bound (.vertex i))) (sub_nonneg.mpr (cos_le_one _))).trans
    (mul_le_mul_of_nonneg_left hcos hc)
  have hh := (div_le_iff₀ E.sin_pos).mp (E.slope_bounds i).1
  have hmul := mul_le_mul_of_nonneg_right hh (div_nonneg hs.1 E.pos.le)
  have hsin := mul_le_mul_of_nonneg_left (E.sin_chord hs) (E.slope_pos i).le
  have hid : 2*E.book.C*E.l*(s/E.l) = 2*E.book.C*s := by field_simp [E.pos.ne']
  rw [hid] at hmul
  unfold addedValue
  linarith only [hg,hmul,hsin]

theorem profile_dominates (u : E.G.Point) : E.oldValue u ≤ E.profile u := by
  cases u with
  | vertex v =>
    change E.g v ≤ E.vertexValue v
    unfold vertexValue
    split
    · have h := E.H_cos
      have hcos : |cos E.l| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
      exact ((le_abs_self _).trans (E.old_bound (.vertex v))).trans
        (h.trans (mul_le_of_le_one_right E.H_pos.le hcos))
    · rfl
  | inside e s =>
    let hs : (s:ℝ) ∈ Icc 0 E.l := Ioo_subset_Icc_self s.property
    rw [← E.G.site_inside e s,E.profile_site e hs]
    split
    · have h := (le_abs_self _).trans (E.old_lip (E.G.site e s) (.vertex e.val.1))
      rw [show dist (E.G.site e s) (.vertex e.val.1) = s from
        (E.G.dist_to_vertex _ _).trans (E.G.toVertex_site_left e hs)] at h
      exact (by linarith only [h] : E.oldValue (E.G.site e s) ≤ E.g e.val.1+E.book.C*s).trans (E.added_lower _ hs)
    · rfl

theorem energy_dominates (z : E.Cone) :
    triangleEnergy E.obtuse E.short (coneLift (phase E.pos) z) ≤ E.energy z := by
  let o := vertex E.pos 2
  have hr := radius_nonneg z
  rw [← rayPoint_coords o z,coneLift_ray _ _ hr,triangleEnergy,E.book.cycleEnergy_ray _ _ _ hr,
    energy,homogeneousExtension_ray _ _ hr]
  exact mul_le_mul_of_nonneg_left (E.profile_dominates _) hr

theorem two_minimizers {τ : ℝ} (hτ : 0 < τ) :
    let a := rayPoint (midpoint E.pos) (τ*E.book.epsilon)
    ∃ x y, x ≠ y ∧ IsMMStep (fun z ↦ (E.energy z : EReal)) τ a x ∧
      IsMMStep (fun z ↦ (E.energy z : EReal)) τ a y :=
  extension_two_minimizers E.obtuse E.short E.pos E.energy E.energy_agrees E.energy_dominates hτ

noncomputable def taylor : TaylorPotential := ⟨taylorAngle,taylorAngle_bounds.1,taylorAngle_bounds.2⟩

end TaylorPotential
end CurvatureSign.GraphCone
