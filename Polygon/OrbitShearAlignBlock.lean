import Polygon.OrbitBandClosure

/-! # A consecutive interval of side labels gives a surviving mirror string -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark
variable {n m k : ℕ} [NeZero n] [NeZero m] {A : Piece n → Prop}
    {F : Fin m → Label n A} {D : Fin k → Order n m (Fin m)}

def block (m a N : ℕ) := univ.filter fun i : Fin m => a ≤ i.val ∧ i.val ≤ a + 2*N

omit [NeZero m] in
@[simp] lemma in_block (a N : ℕ) (i : Fin m) :
    i ∈ block m a N ↔ a ≤ i.val ∧ i.val ≤ a + 2*N := by simp [block]

lemma ordinary_step {i j : Fin m} (h : i.val + 1 = j.val) : i + 1 = j := by
  have h₁ : 1 < m := by omega
  apply Fin.ext
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt h₁,h,Nat.mod_eq_of_lt j.isLt]

omit [NeZero n] in
lemma ordered_pos {O : Order n m (Fin m)} (he : O.lab = Equiv.refl _)
    {i j : Fin m} (h : i.val + 1 = j.val) : O.cyclic.pos i + 1 = O.cyclic.pos j := by
  have h' := O.next i
  simpa only [he,Equiv.refl_apply,ordinary_step h] using h'

theorem surviving_block (i : Fin k) (he : (D i).lab = Equiv.refl _) (a N : ℕ)
    (hN : a+2*N < m)
    (h : ∀ j ∈ block m a N, (F j).chord = false ∧ (D i).cyclic.sign j = false) :
    ∃ o E w, StringOf F D (2*N) (block m a N) o E w ∧ w i ≠ 0 := by
  induction N generalizing a with
  | zero =>
    let z : Fin m := ⟨a,by omega⟩
    have hz : z ∈ block m a 0 := by simp [z]
    have e : block m a 0 = {z} := by
      ext t
      rw [in_block,mem_singleton,Fin.ext_iff]
      dsimp [z]
      omega
    have hc := (h z hz).1
    rw [e]
    exact ⟨_,_,_,StringOf.center z hc,one_ne_zero⟩
  | succ N ih =>
    let T := block m (a+1) N
    let x : Fin m := ⟨a,by omega⟩
    let y : Fin m := ⟨a+2*(N+1),hN⟩
    let p : Fin m := ⟨a+1,by omega⟩
    let q : Fin m := ⟨a+1+2*N,by omega⟩
    have incl : T ⊆ block m a (N+1) := by
      intro j hj
      simp only [T,in_block] at hj ⊢
      omega
    have hx : x ∈ block m a (N+1) := by simp [x]
    have hy : y ∈ block m a (N+1) := by simp [y]
    have hp : p ∈ T := by simp [T,p]
    have hq : q ∈ T := by simp [T,q]
    have hx' : x ∉ T := by simp [T,x]
    have hy' : y ∉ T := by simp only [T,in_block,y];omega
    have hxy : x ≠ y := by simp only [x,y,ne_eq,Fin.ext_iff];omega
    have e : block m a (N+1) = insert x (insert y T) := by
      ext j
      simp only [T,in_block,mem_insert,Fin.ext_iff,x,y]
      omega
    obtain ⟨o,E,w,H,hw⟩ := ih (a+1) (by omega) (fun j hj => h j (incl hj))
    have lx : (D i).Joins x T := by
      refine ⟨p,hp,((D i).cyclic.same).mpr ⟨Or.inl (ordered_pos he rfl),?_⟩⟩
      rw [(h x hx).2,(h p (incl hp)).2]
    have ly : (D i).Joins y T := by
      have e' : q.val+1 = y.val := by dsimp [q,y];omega
      refine ⟨q,hq,((D i).cyclic.same).mpr ⟨Or.inr (ordered_pos he e'),?_⟩⟩
      rw [(h y hy).2,(h q (incl hq)).2]
    rw [e,Nat.mul_succ]
    refine ⟨_,_,_,H.pair x y hx' hy' hxy (h x hx).1 (h y hy).1,?_⟩
    rwa [prune,if_pos (And.intro lx ly)]

end Polygon.Transfer.Shear.Order

