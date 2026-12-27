import Polygon.OrbitShearRaySymmetry
import Polygon.OrbitShearRayStable
import Polygon.OrbitShearFamily

/-! The determinant tests suffice on the original labels alone.
All reflected, reversed and permuted copies then have the prescribed
collisions, with the same property on a common marked neighborhood. -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark Filter Topology
variable {n r : ℕ} [NeZero n] {A : Piece n → Prop} {K : Body}

lemma Label.hits (hn : 5 ≤ n) (L : Label n A) {a : ℕ} (ha : 0 < a) :
    (L.leg a).word ≠ [] := by
  intro h
  have ht := (L.fits a ha).back hn L.winding
  rw [incoming,h,List.reverse_nil,unfolded,point_zero,point_zero,
    (L.fits a ha).start,(L.fits a ha).finish,← neg_sub,neg_inj,endpoints hn] at ht
  have he := congrArg (fun p => inner ℝ (J (axis L.chord L.j)) p) ht
  simp only [vector,inner_sub_right,real_inner_smul_right,J_inner_self,
    real_inner_self_eq_norm_sq,J_norm,axis_unit hn] at he
  have hx := x_pos hn L.positive L.chord
  nlinarith

open Billiard

lemma Label.physical (hn : 5 ≤ n) (hK : Regular n K) (L : Label n A)
    {a : ℕ} (ha : 0 < a) : Trajectory K (L.leg a) 0 ↔ Through (L.leg a) 0 :=
  Billiard.physical (regular (by omega) hK) _ (L.hits hn ha)

lemma Label.stable_copy (hn : 5 ≤ n) (hK : Regular n K) (L : Label n A)
    {a : ℕ} (ha : 0 < a) (ht : Through (L.leg a) 0)
    {M : Leg n} {g : DihedralGroup n} {rev : Bool} (hc : Copy (L.leg a) M g rev) :
    ∀ᶠ x in 𝓝 (0 : space n), Trajectory (OrbitFactor.body (by omega) hK x) M x := by
  have he : M.word ≠ [] := by
    intro h
    have hh := hc.hits.symm
    rw [h,List.length_nil,List.length_eq_zero_iff] at hh
    exact L.hits hn ha hh
  apply Billiard.stable (by omega) hK M he
  rw [velocity,moved_endpoint,pass_iff]
  exact ht.copy hn hK hc

variable {ι : Type} {S : Selection n A ι}

def Selection.checked (S : Selection n A ι) := ∀ i, Through (S.leg i) 0

theorem Order.stable (O : Order n r ι) (hn : 5 ≤ n) (hK : Regular n K)
    (hs : S.checked) :
    ∀ᶠ x in 𝓝 (0 : space n), ∀ j, Trajectory (OrbitFactor.body (by omega) hK x)
      (O.legs hn S j) x :=
  eventually_all.mpr fun j => (S.F _).stable_copy hn hK (S.pos _) (hs _) (O.isCopy hn S j)

variable [NeZero r]

theorem Order.trajectory (O : Order n r ι) (hn : 5 ≤ n) (hK : Regular n K)
    (hr : 3 ≤ r) (hs : S.checked) (hl : O.legal S.F) (j : Fin r) :
    Trajectory K ((O.instantiate hn hr S hl).legs j) 0 := by
  have hc := O.isCopy hn S j
  have he : (O.legs hn S j).word ≠ [] := by
    intro h
    have hh := hc.hits.symm
    rw [h,List.length_nil,List.length_eq_zero_iff] at hh
    exact (S.F _).hits hn (S.pos _) hh
  exact (Billiard.physical (regular (by omega) hK) _ he).mpr
    ((hs _).copy hn hK hc)

end Polygon.Transfer.Shear
