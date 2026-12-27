import Polygon.OrbitCylinderWrapReady
import Polygon.OrbitCylinderWrapPorts

/-! # Single strips with no proper collision, including boundary seams -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray
open scoped Classical
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F : Room}
    {s u v x y z : ℝ} {i : Fin n} {R : Plane → Plane → Prop}

lemma direct (hn : 5 ≤ n) (hF : Has n j a F) (hi : F.locate 0 u = point i 0)
    (hx : 0 < x) (hw : x = width n j) (hv : |v| = half n j (!a))
    (he : y/x*width n j = v-u) :
    ∃ L : Leg n, L.start = i ∧ L.word = [] ∧ outgoing L = F.speed x y := by
  obtain ⟨k,hk⟩ := hF.last hn hv
  have hy : y = v-u := by rwa [← hw,div_mul_cancel₀ _ hx.ne'] at he
  have hh : point k 0 - point i 0 = F.speed x y := by
    have ht : line (point i 0) (F.speed x y) 1 = point k 0 := by
      rw [← hi,Room.travel,one_mul,one_mul,zero_add,← hk,hw,hy,add_sub_cancel]
    rw [line,one_smul,add_comm] at ht
    exact sub_eq_of_eq_add ht.symm
  have hne : unfolded k [] 0 ≠ point i 0 := by
    rw [unfolded,← sub_ne_zero,hh]
    exact (hF.aligned hn i x y).ne hx
  exact ⟨⟨i,k,[],hne⟩,rfl,rfl,hh⟩

end Polygon.Transfer.Shear.Axis.Strips.Wrap
