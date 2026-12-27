import Polygon.BridgeDistance
import Polygon.OrbitShearRayLeg

/-! # An open nonincident side is at least one unit from a regular vertex -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {K : Body} {i j : Fin n}

lemma unit_gap (hn : 5 ≤ n) (hi : j ≠ i) (he : j ≠ i+1)
    {p : Plane} (hp : p ∈ edge (0 : space n) i) :
    1 ≤ dist (point j 0) p := by
  obtain ⟨a,b,ha,hb,h,rfl⟩ := hp
  have hu : b ∈ Icc (0:ℝ) 1 := ⟨hb.le,by linarith⟩
  have ha' : a = 1-b := by linarith
  have hh : a • point i 0 + b • point (i+1) 0 = Chord.onEdge i b := by
    simp [Chord.onEdge,Chord.along,point,ha']
  rw [hh]
  let k := i-j
  have hk : j+k=i := by unfold k; abel
  have h₁ : 1 ≤ k.val := by
    by_contra! h'
    have hz : k = 0 := Fin.ext (by rw [Fin.val_zero];omega)
    rw [hz,add_zero] at hk
    exact hi hk
  have h₂ : k.val+2 ≤ n := by
    by_contra! h'
    have hz : k+1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),
        show k.val+1=n by omega,Nat.mod_self,Fin.val_zero]
    apply he
    rw [← hk,add_assoc,hz,add_zero]
  have h₃ : 1 ≤ dist (point j 0) (Chord.onEdge i b)^2 := by
    by_cases hd : 2 ≤ k.val
    · have hq := Chord.separated (by omega : 3 ≤ n) j hd h₂ (u:=0) (by simp) hu
      rw [hk] at hq
      simpa only [Chord.onEdge,Chord.along,point,map_zero,add_zero,sub_zero,one_smul,zero_smul] using hq
    have hd' : k = 1 := by
      apply Fin.ext
      rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
      omega
    rw [hd'] at hk
    have hv : ((1:Fin n)+1).val = 2 := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : 1+1 < n)]
    have hq := Chord.separated (by omega : 3 ≤ n) (j-1) hv.ge (by omega) (u:=1) (by simp) hu
    rw [show j-1+(1+1)=i by rw [← hk];abel] at hq
    simpa only [Chord.onEdge,Chord.along,point,map_zero,add_zero,sub_self,zero_smul,
      one_smul,zero_add,sub_add_cancel] using hq
  nlinarith [dist_nonneg (x:=point j 0) (y:=Chord.onEdge i b)]

end Polygon.Transfer.Shear.Billiard

