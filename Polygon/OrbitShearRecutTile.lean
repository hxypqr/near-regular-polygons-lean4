import Polygon.OrbitShearRecutRoomIso
import Polygon.OrbitShearRecutReference

/-! # The actual finite family of rooms and the inclined polygon sides -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.RegularTiles
open Real OrbitMark DihedralGroup
variable {n j : ℕ} [NeZero n] {F G : Room} {a : Bool} {s : ℝ}

def tile (i : Fin n) (j : ℕ) (a : Bool) :=
  if a then (base i j).opposite (width n j) else base i j

def Has (n : ℕ) [NeZero n] (j : ℕ) (a : Bool) (F : Room) :=
  j+2 ≤ n ∧ ∃ (i : Fin n) (g : DihedralGroup n), F = (tile i j a).image g

lemma available (hj : j+2 ≤ n) (a : Bool) : ∃ F : Room, Has n j a F :=
  ⟨_,hj,0,1,rfl⟩

lemma Has.neighbor (h : Has n j a F) (k : Fin n) :
    Has n j (!a) (F.neighbor (width n j) k) := by
  obtain ⟨hj,i,g,rfl⟩ := h
  have he : tile i j (!a) = (tile i j a).opposite (width n j) := by
    cases a <;> simp [tile,Room.opposite_twice]
  refine ⟨hj,i,Room.mirror k*g,?_⟩
  rw [Room.neighbor,← Room.opposite_image,Room.image_mul,he]

def Rim (n : ℕ) [NeZero n] (p q : Plane) : Prop :=
  ∃ i : Fin n, (p = vertex n i ∧ q = vertex n (i+1)) ∨
                (p = vertex n (i+1) ∧ q = vertex n i)

variable {p q : Plane}

lemma Rim.swap (h : Rim n p q) : Rim n q p := by
  obtain ⟨i,h|h⟩ := h
  · exact ⟨i,.inr h.symm⟩
  · exact ⟨i,.inl h.symm⟩

lemma Rim.push (g : DihedralGroup n) (i : Fin n) :
    Rim n (ortho g (vertex n i)) (ortho g (vertex n (i+1))) := by
  rw [ortho_vertex,ortho_vertex]
  cases g with
  | r j =>
    exact ⟨posIdx j+i,.inl ⟨rfl,by simp [perm,add_assoc]⟩⟩
  | sr j =>
    refine ⟨-(posIdx j+(i+1)),.inr ⟨?_,rfl⟩⟩
    congr 1
    simp [perm]
    abel

lemma Rim.image (h : Rim n p q) (g : DihedralGroup n) :
    Rim n (ortho g p) (ortho g q) := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact push g i
  · exact (push g i).swap

lemma base_rim (hn : 5 ≤ n) (i : Fin n) (j : ℕ) (hs : switch s) :
    Rim n ((base i j).locate 0 (s*half n j false))
      ((base i j).locate (width n j) (s*half n j true)) := by
  rcases hs with rfl|rfl
  · rw [one_mul,one_mul,(base_left hn i j).2,(base_right hn i j).2]
    exact ⟨_,.inl ⟨rfl,rfl⟩⟩
  rw [neg_one_mul,neg_one_mul,(base_left hn i j).1,(base_right hn i j).1]
  exact ⟨i-1,.inr ⟨by rw [sub_add_cancel],rfl⟩⟩

lemma Has.rim (hn : 5 ≤ n) (h : Has n j a F) (hs : switch s) :
    Rim n (F.locate 0 (s*half n j a)) (F.locate (width n j) (s*half n j (!a))) := by
  obtain ⟨_,i,g,rfl⟩ := h
  rw [Room.image_locate,Room.image_locate]
  apply Rim.image
  cases a with
  | false => exact base_rim hn i j hs
  | true =>
    have hs' : switch (-s) := by rcases hs with rfl|rfl <;> simp [switch]
    simp only [tile,if_true,Room.opposite_locate,sub_self,sub_zero,Bool.not_true]
    simpa only [neg_mul] using (base_rim hn i j hs').swap

lemma Has.first (hn : 5 ≤ n) (h : Has n j a F) {u : ℝ}
    (hu : |u| = half n j a) : ∃ i : Fin n, F.locate 0 u = point i 0 := by
  obtain ⟨s,hs,he⟩ : ∃ s : ℝ, switch s ∧ u = s * half n j a := by
    rcases (abs_eq (half_ge_zero hn h.1 _)).mp hu with hu|hu
    · exact ⟨1,.inl rfl,by rwa [one_mul]⟩
    · exact ⟨-1,.inr rfl,by rwa [neg_one_mul]⟩
  rw [he]
  obtain ⟨i,h₁|h₁⟩ := h.rim hn hs
  · exact ⟨i,by rw [point_zero];exact h₁.1⟩
  · exact ⟨i+1,by rw [point_zero];exact h₁.1⟩

lemma Has.last (hn : 5 ≤ n) (h : Has n j a F) {v : ℝ}
    (hv : |v| = half n j (!a)) : ∃ i : Fin n, F.locate (width n j) v = point i 0 := by
  obtain ⟨s,hs,he⟩ : ∃ s : ℝ, switch s ∧ v = s * half n j (!a) := by
    rcases (abs_eq (half_ge_zero hn h.1 _)).mp hv with hv|hv
    · exact ⟨1,.inl rfl,by rwa [one_mul]⟩
    · exact ⟨-1,.inr rfl,by rwa [neg_one_mul]⟩
  rw [he]
  obtain ⟨i,h₁|h₁⟩ := h.rim hn hs
  · exact ⟨i+1,by rw [point_zero];exact h₁.2⟩
  · exact ⟨i,by rw [point_zero];exact h₁.2⟩

end Polygon.Transfer.Shear.Axis.Strips.RegularTiles

