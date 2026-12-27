import Polygon.OrbitShearReadMirror

/-! # The two possible entrance frames through each marked chord -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Scan
open Real OrbitMark RegularTiles
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

def Enters (i : Fin n) (X Y : Plane) : Prop :=
  ∃ (j : ℕ) (a : Bool) (F : Room) (u : ℝ), Has n j a F ∧ |u| = half n j a ∧
    F.locate 0 u = point i 0 ∧ F.X = X ∧ F.Y = Y

lemma increasing (hn : 5 ≤ n) (i : Fin n) {j : ℕ} (hj : j+2 ≤ n) :
    Enters i (J (up i j)) (up i j) ∧ Enters i (J (up i j)) (-up i j) := by
  have hr := half_ge_zero hn hj false
  constructor
  · refine ⟨j,false,(tile i j false).image (1 : DihedralGroup n),-half n j false,
      ⟨hj,i,1,rfl⟩,by rw [abs_neg,abs_of_nonneg hr],?_,?_,?_⟩
    · rw [Room.image_locate,ortho_one,point_zero]
      exact (base_left hn i j).1
    · exact ortho_one _
    · exact ortho_one _
  · refine ⟨j,false,(tile i j false).image (exchange i j),half n j false,
      ⟨hj,i,exchange i j,rfl⟩,abs_of_nonneg hr,?_,?_,?_⟩
    · rw [Room.image_locate,show tile i j false = base i j by rfl,(base_left hn i j).2,
        exchange_vertex,point_zero]
      congr 1
      abel
    · change ortho (exchange i j) (J (up i j)) = _
      rw [exchange_J,exchange_up hn,map_neg,neg_neg]
    · exact exchange_up hn i j

lemma decreasing (hn : 5 ≤ n) (i : Fin n) {j : ℕ} (hj : j+2 ≤ n) :
    Enters i (-J (up i (j+2))) (up i (j+2)) ∧ Enters i (-J (up i (j+2))) (-up i (j+2)) := by
  have hr := half_ge_zero hn hj true
  have he := up_next hn (i+1) j
  rw [add_sub_cancel_right] at he
  have h₁ : (tile (i+1) j true).locate 0 (half n j true) = vertex n i := by
    simp only [tile,if_true,Room.opposite_locate,sub_zero,(base_right hn (i+1) j).1,
      add_sub_cancel_right]
  have h₂ : (tile (i+1) j true).locate 0 (-half n j true) = vertex n (i+((j+2:ℕ):Fin n)) := by
    rw [tile,if_pos rfl,Room.opposite_locate,sub_zero,neg_neg,(base_right hn (i+1) j).2]
    congr 1
    rw [show j+2 = j.succ.succ by omega,Nat.cast_succ,Nat.cast_succ]
    abel
  constructor
  · refine ⟨j,true,(tile (i+1) j true).image (exchange i (j+2)),-half n j true,
      ⟨hj,i+1,exchange i (j+2),rfl⟩,by rw [abs_neg,abs_of_nonneg hr],?_,?_,?_⟩
    · rw [Room.image_locate,h₂,exchange_vertex,point_zero]
      congr 1
      abel
    · change ortho (exchange i (j+2)) (-J (up (i+1) j)) = _
      rw [← he,map_neg,exchange_J,exchange_up hn,map_neg,neg_neg]
    · change ortho (exchange i (j+2)) (-up (i+1) j) = _
      rw [← he,map_neg,exchange_up hn,neg_neg]
  · refine ⟨j,true,(tile (i+1) j true).image (1 : DihedralGroup n),half n j true,
      ⟨hj,i+1,1,rfl⟩,abs_of_nonneg hr,?_,?_,?_⟩
    · rw [Room.image_locate,h₁,ortho_one,point_zero]
    · change ortho (1 : DihedralGroup n) (-J (up (i+1) j)) = _
      rw [ortho_one,he]
    · change ortho (1 : DihedralGroup n) (-up (i+1) j) = _
      rw [ortho_one,he]

end Polygon.Transfer.Shear.Axis.Strips.Scan

