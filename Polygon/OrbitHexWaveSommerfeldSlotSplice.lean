import Polygon.OrbitHexWaveSommerfeldSlotBox

/-! Separate one spatial site by a volume-preserving coordinate
permutation. All the remaining sites and all frequencies are outer
parameters. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {n : ℕ}

def splice (i : Fin (n+1)) (X : Fin n → Plane) (y : Plane) : Fin (n+1) → Plane :=
  Fin.insertNth (α:=fun _ => Plane) i y X

lemma splice_same (i : Fin (n+1)) (X : Fin n → Plane) (y : Plane) : splice i X y i = y :=
  Fin.insertNth_apply_same _ _ _

lemma splice_other {i j : Fin (n+1)} (h : j ≠ i) (X : Fin n → Plane) (y : Plane) :
    splice i X y j = splice i X 0 j := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  rw [splice,splice,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]

lemma step_distinct (hn : 1 ≤ n) (i : Fin (n+1)) : i+1 ≠ i := by
  intro he
  have h : (1 : Fin (n+1)) = 0 := add_left_cancel (he.trans (add_zero i).symm)
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < n+1 by omega)] at hv

lemma previous_distinct (hn : 1 ≤ n) (i : Fin (n+1)) : previous i ≠ i := by
  intro he
  exact step_distinct hn i (by simpa only [he] using previous_step i)

theorem integral_splice (i : Fin (n+1)) {f : CycleSpace n → ℂ} (hf : Integrable f) :
    (∫ z, f z) = ∫ Q : Fin (n+1) → ℝ, ∫ X : Fin n → Plane, ∫ y : Plane, f (splice i X y,Q) := by
  have hi : Integrable f (volume.prod volume) := hf
  refine (integral_prod_symm _ hi).trans (integral_congr_ae ?_)
  filter_upwards [hi.prod_left_ae] with Q hQ
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Plane) i).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Plane) i).symm _
  refine (he.integral_comp' (fun X => f (X,Q))).symm.trans ?_
  have hu : Integrable ((fun X => f (X,Q)) ∘ e) (volume.prod volume) :=
    he.integrable_comp_of_integrable hQ
  exact integral_prod_symm _ hu

end Polygon.Transfer.NormalForm.Sectors

