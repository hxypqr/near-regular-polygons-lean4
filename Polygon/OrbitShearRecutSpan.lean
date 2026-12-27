import Polygon.OrbitShearRecutAdjacency

/-! # Which vertical chord is a side? -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.RegularTiles
open Real OrbitMark Billiard
open scoped Fin.CommRing
variable {n j : ℕ} [NeZero n] {a : Bool} {F : Room} {p q : Plane} {K : Body}

lemma Rim.pull {g : DihedralGroup n} (h : Rim n (OrbitMark.ortho g p) (OrbitMark.ortho g q)) : Rim n p q := by
  have hh := h.image g⁻¹
  rwa [← ortho_mul,← ortho_mul,inv_mul_cancel,ortho_one,ortho_one] at hh

lemma rim_iff (hn : 5 ≤ n) (H : Arena (0 : space n) K) (i : Fin n) {k : ℕ} (hk : k ≤ n) :
    Rim n (vertex n i) (vertex n (i+(k:Fin n))) ↔ k=1 ∨ k+1=n := by
  have he : Function.Injective (vertex n) := by
    intro a b h
    exact H.injective (by change point a 0 = point b 0;rw [point_zero,point_zero];exact h)
  have hz : ((n:ℕ):Fin n) = 0 := by
    apply Fin.ext
    simp
  have hmod (j : ℕ) (hj : j ≤ n) (hm : (j:Fin n)=0) : j=0 ∨ j=n := by
    rcases hj.eq_or_lt with h|h
    · exact .inr h
    · left
      have ht := congrArg Fin.val hm
      rwa [Fin.val_natCast,Fin.val_zero,Nat.mod_eq_of_lt h] at ht
  constructor
  · rintro ⟨l,⟨hl,hk'⟩|⟨hl,hk'⟩⟩
    · have eq := he hk'
      rw [he hl] at eq
      have h₀ := add_left_cancel eq
      have h₁ := congrArg Fin.val h₀
      rw [Fin.val_natCast,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)] at h₁
      rcases hk.eq_or_lt with rfl|h
      · simp at h₁
      · exact .inl (by rwa [Nat.mod_eq_of_lt h] at h₁)
    · have h₀ := he hl
      rw [← he hk',add_assoc] at h₀
      have h₁ : (k:Fin n)+1 = 0 := add_left_cancel (h₀.symm.trans (add_zero i).symm)
      have h₂ : k < n := by
        by_contra! h
        rw [hk.antisymm h,hz,zero_add] at h₁
        have hh := congrArg Fin.val h₁
        rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),Fin.val_zero] at hh
        contradiction
      have hh := hmod (k+1) h₂ (by rwa [Nat.cast_succ])
      omega
  · rintro (rfl|hk')
    · exact ⟨i,.inl ⟨rfl,by rw [Nat.cast_one]⟩⟩
    · refine ⟨i+(k:Fin n),.inr ⟨?_,rfl⟩⟩
      rw [add_assoc,← Nat.cast_succ,Nat.succ_eq_add_one,hk',hz,add_zero]

lemma Has.right_rim (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (h : Has n j a F) :
    Rim n (F.locate (width n j) (-half n j (!a))) (F.locate (width n j) (half n j (!a))) ↔
      (if a then j else j+2)=1 ∨ (if a then j else j+2)+1=n := by
  obtain ⟨hj,i,g,rfl⟩ := h
  rw [Room.image_locate,Room.image_locate,show ∀ p q : Plane,
    Rim n (OrbitMark.ortho g p) (OrbitMark.ortho g q) ↔ Rim n p q from fun p q => ⟨Rim.pull,fun h => h.image g⟩]
  cases a with
  | false =>
    simp only [tile,Bool.false_eq_true,if_false,Bool.not_false]
    rw [(base_right hn i j).1,(base_right hn i j).2]
    have ht : i-1 + ((j+2:ℕ):Fin n) = i+(j:Fin n)+1 := by
      rw [show j+2 = (j+1)+1 by omega,Nat.cast_succ,Nat.cast_succ];abel
    rw [← ht]
    exact rim_iff hn H _ hj
  | true =>
    simp only [tile,if_true,Bool.not_true,Room.opposite_locate,sub_self,neg_neg]
    rw [(base_left hn i j).2,(base_left hn i j).1]
    exact (show Rim n _ _ ↔ Rim n _ _ from ⟨Rim.swap,Rim.swap⟩).trans
      (rim_iff hn H i (by omega : j ≤ n))

end Polygon.Transfer.Shear.Axis.Strips.RegularTiles

