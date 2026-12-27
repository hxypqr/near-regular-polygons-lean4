import Polygon.OrbitShearRecutMiddle

/-! # Matching frames on the common vertical chords -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.RegularTiles
open Real OrbitMark Billiard
variable {n j : ℕ} [NeZero n] {a : Bool} {F : Room} {u v : ℝ} {K : Body}

lemma forwards (hn : 5 ≤ n) (i : Fin n) (j : ℕ) (v : ℝ) :
    (base i j).locate (width n j) v = (base (i-1) (j+2)).locate 0 v ∧
      ∀ x y, (base i j).speed x y = (base (i-1) (j+2)).speed x y := by
  constructor
  · rw [Room.locate,Room.locate,zero_smul,add_zero,base_next hn]
    exact congrArg (_ + v • ·) (up_next hn _ _).symm
  · intro x y
    simp only [Room.speed,base,up_next hn]

lemma Has.go (hn : 5 ≤ n) (h : Has n j false F) (hm : j+2+2 ≤ n) (v : ℝ) :
    ∃ G, Has n (j+2) false G ∧ F.locate (width n j) v = G.locate 0 v ∧
      ∀ x y, F.speed x y = G.speed x y := by
  obtain ⟨_,i,g,rfl⟩ := h
  refine ⟨_,⟨hm,i-1,g,rfl⟩,?_,?_⟩
  · rw [Room.image_locate,Room.image_locate,(show tile i j false = base i j by rfl),
      (forwards hn i j v).1]
    rfl
  · intro x y
    rw [Room.image_speed,Room.image_speed]
    exact congrArg _ ((forwards hn i j v).2 x y)

lemma Has.back (hn : 5 ≤ n) (h : Has n (j+2) true F) (v : ℝ) :
    ∃ G, Has n j true G ∧ F.locate (width n (j+2)) v = G.locate 0 v ∧
      ∀ x y, F.speed x y = G.speed x y := by
  obtain ⟨hm,i,g,rfl⟩ := h
  have he := forwards hn (i+1) j (-v)
  rw [add_sub_cancel_right] at he
  refine ⟨_,⟨by omega,i+1,g,rfl⟩,?_,?_⟩
  · simp only [tile,if_true,Room.image_locate,Room.opposite_locate,sub_self,sub_zero,he.1]
  · intro x y
    simp only [tile,if_true,Room.image_speed]
    simpa only [Room.speed,Room.opposite,smul_neg,neg_smul] using
      congrArg (OrbitMark.ortho g) (he.2 (-x) (-y)).symm

theorem Has.joins (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    {C D : Cell n} (h : C.follows D) (hF : Has n C.j C.right F) :
    ∃ G, Has n D.j D.left G ∧ F.locate (width n C.j) C.v = G.locate 0 D.u ∧
      ((G.locate 0 D.u ∈ interior K.pts ∧ ∀ x y, F.speed x y = G.speed x y) ∨
        ∃ i : Fin n, G.locate 0 D.u ∈ Billiard.edge 0 i ∧
          ∀ x y, reflect 0 i (F.speed x y) = G.speed x y) := by
  obtain ⟨hs,hv,hu,he⟩ := h
  have hh : |C.v| < half n C.j (!C.right) := by rwa [C.out_right]
  rw [← hv]
  have hR := hF.right_rim hn H
  change _ ↔ C.stop=1 ∨ C.stop+1=n at hR
  by_cases hc : C.j = D.j
  · have ha : D.left = !C.right := by
      unfold Cell.stop Cell.start at hs
      cases hl : D.left <;> cases hr : C.right <;> simp [hl,hr] at hs ⊢ <;> omega
    obtain ⟨G,i,hG,hp,hi,hvel⟩ := hF.seam hn hh (hR.mpr (he hc))
    rw [ha,← hc]
    exact ⟨G,hG,hp,.inr ⟨i,by rwa [← hp],hvel⟩⟩
  have hn' : ¬ (C.stop = 1 ∨ C.stop+1=n) := by
    have hu := C.valid
    have hv := D.valid
    unfold Cell.stop Cell.start at hs
    unfold Cell.stop
    cases hl : D.left <;> cases hr : C.right <;> simp [hl,hr] at hs ⊢ <;> omega
  have hi := hF.inner hn H hh (fun he => hn' (hR.mp he))
  suffices h : ∃ G, Has n D.j D.left G ∧ F.locate (width n C.j) C.v = G.locate 0 C.v ∧
      ∀ x y, F.speed x y = G.speed x y by
    obtain ⟨G,hG,hp,he⟩ := h
    exact ⟨G,hG,hp,.inl ⟨by rwa [← hp],he⟩⟩
  unfold Cell.stop Cell.start at hs
  cases hl : D.left <;> cases hr : C.right <;> simp [hl,hr] at hs
  · rw [← hs]
    rw [hr] at hF
    exact hF.go hn (hs.symm ▸ D.valid) C.v
  · contradiction
  · contradiction
  · rw [hr,hs] at hF
    rw [hs]
    exact hF.back hn C.v

end Polygon.Transfer.Shear.Axis.Strips.RegularTiles

