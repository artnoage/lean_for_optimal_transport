module

public import CurvatureSign.GraphCones.ThetaArrival
public import CurvatureSign.GraphCones.TaylorCycleCone

/-!
# A circle of circumference 2β as the two low pages of the theta book

The origin of arclength is a parameter. On Taylor's cycle it is the midpoint
opposite p. Both orientations of the circle are retained as distinct pages.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.ThetaBook

open Set Real EVIPaper EVIPaper.PhysicalCone

variable (T : ThetaBook) {P : ℝ} (hP : P = 2*T.β)

noncomputable def lowTrace (s : ℝ) : T.graph.Point :=
  if s ≤ T.β then T.graph.site T.firstPage s else T.graph.site T.observerPage (2*T.β-s)

private theorem lowTrace_first {s : ℝ} (hs : s ≤ T.β) :
    T.lowTrace s = T.graph.site T.firstPage s := by simp [lowTrace,hs]

private theorem lowTrace_other {s : ℝ} (hs : T.β ≤ s) :
    T.lowTrace s = T.graph.site T.observerPage (2*T.β-s) := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [T.lowTrace_first le_rfl,show 2*T.β-T.β=T.β by ring]
    exact (T.graph.site_end T.firstPage).trans (T.graph.site_end T.observerPage).symm
  · simp [lowTrace,hs.not_ge]

include hP in
private theorem lowTrace_ordered {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ P) :
    dist (T.lowTrace s) (T.lowTrace t) = dist (s : AddCircle P) (t : AddCircle P) := by
  have hp : 0 < P := by linarith only [hP,T.positive]
  rw [TetrahedralCycle.circle_dist_min hp hst (by linarith only [ht,hs])]
  by_cases hb : t ≤ T.β
  · rw [T.lowTrace_first (hst.trans hb),T.lowTrace_first hb,
      T.graph.dist_site T.firstPage ⟨hs,hst.trans hb⟩ ⟨hs.trans hst,hb⟩,
      abs_of_nonpos (sub_nonpos.mpr hst),neg_sub,min_eq_left (by linarith only [hb,hs,hP])]
  by_cases ha : T.β ≤ s
  · have hs' : 2*T.β-s ∈ Icc 0 T.β := ⟨by linarith only [ht,hst,hP],by linarith only [ha]⟩
    have ht' : 2*T.β-t ∈ Icc 0 T.β := ⟨by linarith only [ht,hP],by linarith only [ha,hst]⟩
    rw [T.lowTrace_other ha,T.lowTrace_other (ha.trans hst),T.graph.dist_site T.observerPage hs' ht',
      show 2*T.β-s-(2*T.β-t)=t-s by ring,abs_of_nonneg (sub_nonneg.mpr hst),
      min_eq_left (by linarith only [hP,ha,ht])]
  · have hd : T.firstPage ≠ T.observerPage := fun he ↦ Nat.zero_ne_one (congrArg Fin.val he)
    rw [T.lowTrace_first (le_of_not_ge ha),T.lowTrace_other (le_of_not_ge hb),
      theta_dist T.pages T.positive T.firstPage T.observerPage ⟨hs,le_of_not_ge ha⟩
        ⟨by linarith only [ht,hP],by linarith only [hb]⟩,ite_eq_right hd,
      show 2*T.β-s-(2*T.β-t)=t-s by ring,show s+(2*T.β-t)=P-(t-s) by linarith only [hP],min_comm]

include hP in
theorem lowTrace_dist {s t : ℝ} (hs : s ∈ Icc 0 P) (ht : t ∈ Icc 0 P) :
    dist (T.lowTrace s) (T.lowTrace t) = dist (s : AddCircle P) (t : AddCircle P) := by
  rcases le_total s t with h | h
  · exact T.lowTrace_ordered hP hs.1 h ht.2
  · rw [dist_comm,dist_comm (s : AddCircle P)]
    exact T.lowTrace_ordered hP ht.1 h hs.2

noncomputable def lowRepresentative (u : AddCircle P) : ℝ :=
  letI : Fact (0 < P) := ⟨hP ▸ mul_pos (by norm_num) T.positive⟩
  (AddCircle.equivIco P 0 u).val

private theorem lowRepresentative_spec (u : AddCircle P) :
    T.lowRepresentative hP u ∈ Icc 0 P ∧ ((T.lowRepresentative hP u : ℝ) : AddCircle P) = u := by
  let _ : Fact (0 < P) := ⟨hP ▸ mul_pos (by norm_num) T.positive⟩
  have h := (AddCircle.equivIco P 0 u).property
  exact ⟨⟨h.1,h.2.le.trans (zero_add _).le⟩,AddCircle.coe_equivIco⟩

noncomputable def lowEmbedding (A : ℝ) (u : AddCircle P) : T.graph.Point :=
  T.lowTrace (T.lowRepresentative hP (u-(A : AddCircle P)))

theorem lowEmbedding_isometry (A : ℝ) : Isometry (T.lowEmbedding hP A) := by
  apply Isometry.of_dist_eq
  intro u v
  unfold lowEmbedding
  rw [T.lowTrace_dist hP (T.lowRepresentative_spec hP _).1 (T.lowRepresentative_spec hP _).1,
    (T.lowRepresentative_spec hP _).2,(T.lowRepresentative_spec hP _).2,dist_sub_right]

private theorem lowEmbedding_coe (A : ℝ) {s : ℝ} (hs : s ∈ Icc 0 P) :
    T.lowEmbedding hP A ↑(A+s) = T.lowTrace s := by
  apply dist_eq_zero.mp
  unfold lowEmbedding
  rw [T.lowTrace_dist hP (T.lowRepresentative_spec hP _).1 hs,(T.lowRepresentative_spec hP _).2,
    AddCircle.coe_add,add_sub_cancel_left,dist_self]

theorem lowEmbedding_plus (A : ℝ) {s : ℝ} (hs : s ∈ Icc 0 T.β) :
    T.lowEmbedding hP A ↑(A+s) = T.graph.site T.firstPage s :=
  (T.lowEmbedding_coe hP A ⟨hs.1,by linarith only [hs.2,hP,T.positive]⟩).trans (T.lowTrace_first hs.2)

theorem lowEmbedding_minus (A : ℝ) {s : ℝ} (hs : s ∈ Icc 0 T.β) :
    T.lowEmbedding hP A ↑(A-s) = T.graph.site T.observerPage s := by
  have he : ((A+(P-s) : ℝ) : AddCircle P) = ↑(A-s) := by
    rw [show A+(P-s) = (A-s)+P by ring,AddCircle.coe_add_period]
  rw [← he,T.lowEmbedding_coe hP A ⟨by linarith only [hs.2,hP,T.positive],by linarith only [hs.1]⟩,
    T.lowTrace_other (by linarith only [hP,hs.2]),show 2*T.β-(P-s)=s by linarith only [hP]]

include hP in
theorem circle_pages (A : ℝ) (u : AddCircle P) :
    ∃ s ∈ Icc 0 T.β, u = ↑(A+s) ∨ u = ↑(A-s) := by
  let r := T.lowRepresentative hP (u-(A : AddCircle P))
  have hr : r ∈ Icc 0 P := (T.lowRepresentative_spec hP _).1
  have hv : (r : AddCircle P) = u-(A : AddCircle P) := (T.lowRepresentative_spec hP _).2
  have hu : u = ↑(A+r) := by rw [AddCircle.coe_add,hv,add_sub_cancel]
  rcases le_or_gt r T.β with h | h
  · exact ⟨r,⟨hr.1,h⟩,Or.inl hu⟩
  · refine ⟨P-r,⟨sub_nonneg.mpr hr.2,by linarith only [h,hP]⟩,Or.inr ?_⟩
    rw [hu,show A-(P-r)=(A+r)-P by ring,AddCircle.coe_sub,AddCircle.coe_period,sub_zero]

end CurvatureSign.GraphCone.ThetaBook
