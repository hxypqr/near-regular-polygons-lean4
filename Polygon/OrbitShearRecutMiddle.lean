import Polygon.OrbitShearRecutSpan

/-! # Interior points of vertical chord cuts -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.RegularTiles
open Real OrbitMark Billiard
variable {n j : ℕ} [NeZero n] {a : Bool} {F : Room} {u v s r A w : ℝ} {K : Body}

lemma interpolate_chord (hw : |v| < A) (w : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ G : Room, G.locate w v =
      (1-t) • G.locate w (-A) + t • G.locate w A := by
  have h := (abs_nonneg _).trans_lt hw
  obtain ⟨ha,hb⟩ := abs_lt.mp hw
  let t := (v+A)/(2*A)
  have ht : t*(2*A) = v+A := div_mul_cancel₀ _ (by positivity)
  refine ⟨t,div_pos (by linarith) (by positivity),(div_lt_one (by positivity)).mpr (by linarith),?_⟩
  intro G
  have he : v = (1-t)*(-A)+t*A := by linarith
  conv_lhs => rw [he]
  unfold Room.locate
  module

lemma vertex_clear (H : Arena (0 : space n) K) {i k : Fin n} (hne : point i 0 ≠ point k 0)
    (hr : ¬Rim n (point i 0) (point k 0)) : clear (0 : space n) (point i 0) (point k 0) := by
  have side (j l : Fin n) (h : 1 ≤ face 0 j (point l 0)) : l=j ∨ l=j+1 := by
    by_contra! e
    exact h.not_gt (H.oriented.off _ _ e.1 e.2)
  intro j
  by_contra! h
  rw [point_zero,point_zero] at hr
  rcases side j i h.1 with rfl|hi <;> rcases side _ k h.2 with hk|hk
  · exact hne (by rw [hk])
  · exact hr ⟨_,.inl ⟨rfl,by rw [hk]⟩⟩
  · exact hr ⟨j,.inr ⟨by rw [hi],by rw [hk]⟩⟩
  · exact hne (by rw [hi,hk])

lemma Has.inner (hn : 5 ≤ n) (H : Arena (0 : space n) K) (h : Has n j a F)
    (hv : |v| < half n j (!a))
    (hr : ¬Rim n (F.locate (width n j) (-half n j (!a))) (F.locate (width n j) (half n j (!a)))) :
    F.locate (width n j) v ∈ interior K.pts := by
  let A := half n j (!a)
  have hp : 0 < A := (abs_nonneg _).trans_lt hv
  have he : F.locate (width n j) (-A) ≠ F.locate (width n j) A := by
    intro h₀
    have ht := add_left_cancel h₀
    have hz : (-A-A) • F.Y = 0 := by rw [sub_smul,ht,sub_self]
    rcases smul_eq_zero.mp hz with hz|hz
    · linarith
    · have hu := (h.ortho hn).2.1
      rw [hz,norm_zero] at hu
      linarith
  obtain ⟨i,hi⟩ := h.last hn (v := -A) (by rw [abs_neg,abs_of_pos hp])
  obtain ⟨k,hk⟩ := h.last hn (v := A) (abs_of_pos hp)
  change ¬Rim n (F.locate (width n j) (-A)) (F.locate (width n j) A) at hr
  rw [hi,hk] at he hr
  obtain ⟨t,ht,ht',hm⟩ := interpolate_chord hv (width n j)
  rw [hm F]
  change (1-t) • F.locate (width n j) (-A) + t • F.locate (width n j) A ∈ _
  rw [hi,hk]
  exact H.open_interval (H.vertex_mem _) (H.vertex_mem _) (vertex_clear H he hr) ⟨ht,ht'⟩

lemma Has.seam (hn : 5 ≤ n) (h : Has n j a F)
    (hv : |v| < half n j (!a))
    (hr : Rim n (F.locate (width n j) (-half n j (!a))) (F.locate (width n j) (half n j (!a)))) :
    ∃ (G : Room) (i : Fin n), Has n j (!a) G ∧
      F.locate (width n j) v = G.locate 0 v ∧ F.locate (width n j) v ∈ Billiard.edge 0 i ∧
      ∀ x y, reflect 0 i (F.speed x y) = G.speed x y := by
  obtain ⟨i,h₀,h₁,hi⟩ := hr.witness
  obtain ⟨t,ht,ht',he⟩ := interpolate_chord hv (width n j)
  refine ⟨_,i,h.neighbor i,?_,by rw [he F];exact hi t ht ht',fun x y => Room.neighbor_speed hn _ _ _ _ _⟩
  rw [Room.neighbor_locate,sub_zero]
  have hf : F.locate (width n j) (-v) = (1-t) • F.locate (width n j) (half n j (!a)) +
      t • F.locate (width n j) (-half n j (!a)) := by
    have ha := he ⟨F.o,F.X,-F.Y⟩
    simpa only [Room.locate,smul_neg,neg_smul,neg_neg] using ha
  rw [hf,map_add,map_smul,map_smul,h₀,h₁,he F]

end Polygon.Transfer.Shear.Axis.Strips.RegularTiles

