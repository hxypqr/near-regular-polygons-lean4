import Polygon.OrbitCylinderEveryTest

/-! # Starting both twist constructions on the actual regular table -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Billiard Axis
variable {n : ℕ} [NeZero n] {K : Body}

lemma span_two_clear (hn : 5 ≤ n) (hK : Regular n K) (i : Fin n) :
    clear (0 : space n) (point i 0) (point (i+1+1) 0) := by
  let H := regular (by omega) hK
  intro j
  by_cases hi : i = j
  · subst j
    exact .inr (H.oriented.off i _ (H.successive i).2 (H.successive (i+1)).1)
  by_cases he : i = j+1
  · subst i
    have h : j+1+1+1 ≠ j := by
      intro e
      have ha : (1+1+1 : Fin n) = 0 := add_left_cancel (a:=j) (by
        rw [add_zero,← add_assoc,← add_assoc];exact e)
      have hb := congrArg Fin.val ha
      simp only [Fin.val_add,Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (show 1 < n by omega),
        Nat.mod_eq_of_lt (show 1+1 < n by omega),Nat.mod_eq_of_lt (show 1+1+1 < n by omega)] at hb
      omega
    exact .inr (H.oriented.off j _ h (H.successive (j+1)).2)
  exact .inl (H.oriented.off j _ hi he)

theorem start_ray (hn : 5 ≤ n) (hK : Regular n K) (c : Bool) :
    Projected n K (initial n c) (q n c) := by
  cases c
  · exact .inl ⟨rfl,.inl rfl⟩
  let i : Fin n := 0
  have hp := (Axis.short hn true).1
  have hv : unfolded (stop true i) [] 0 - point i 0 = q n true • axis true i := by
    simpa [unfolded,point] using endpoints hn true i
  have he : unfolded (stop true i) [] 0 ≠ point i 0 := by
    rw [← sub_ne_zero,hv]
    exact smul_ne_zero hp.ne' (norm_ne_zero_iff.mp (by rw [axis_unit hn];norm_num))
  let M : Leg n := ⟨i,stop true i,[],he⟩
  have ht : Trajectory K M 0 := (test (regular (by omega) hK) M).mpr
    ⟨trivial,fun _ => span_two_clear hn hK i⟩
  have hl : M.length 0 = q n true := by
    change ‖unfolded (stop true i) [] 0 - point i 0‖ = _
    rw [hv,norm_smul,axis_unit hn,Real.norm_eq_abs,abs_of_pos hp,mul_one]
  have hb : bearing M = initial n true := by
    change InnerProductGeometry.angle (side i) (unfolded (stop true i) [] 0 - point i 0) = _
    rw [hv,axis]
    apply launch_value hn _ hp
    have h := Twist.angle_range hn
    change Twist.angle n ∈ Set.Icc (0:ℝ) π
    exact ⟨h.1.le,by linarith [pi_pos,h.2]⟩
  exact .inr ⟨M,ht,hl,by rw [hb];rfl⟩

end Polygon.Transfer.Shear
