import Polygon.OrbitCylinderUntwist
import Polygon.OrbitShearRecutLaunch
import Polygon.OrbitShearOrbitChain

/-! # From a folded short displacement to a physical copy -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Axis Billiard OrbitMark
variable {n : ℕ} [NeZero n] {A : Piece n → Prop} {K : Body}

/-- At zero shear, the side lies on the boundary and is counted in
either of its incident frames. Interior short chords are tested by Trip. -/
def BaseRay (n : ℕ) [NeZero n] (K : Body) (c : Bool) (θ : ℝ) : Prop :=
  (c = false ∧ (θ = 0 ∨ θ = wedge n)) ∨
  ∃ M : Leg n, Trajectory K M 0 ∧ M.length 0 = q n c ∧ bearing M = θ

lemma BaseRay.options (hn : 5 ≤ n) (hK : Regular n K) {c : Bool} {θ : ℝ}
    (h : BaseRay n K c θ) :
    θ = initial n c ∨ θ = wedge n - initial n c := by
  rcases h with ⟨rfl,h⟩|⟨M,hm,hl,rfl⟩
  · simpa [initial] using h
  · exact short_bearing hn hK hm c hl

theorem Label.launch_of_base (hn : 5 ≤ n) (hK : Regular n K) (L : Label n A)
    {a : ℕ} (ha : 0 < a) {M : Leg n} (hm : Trajectory K M 0)
    (h : ∃ θ, BaseRay n K L.chord θ ∧ |bearing M - θ| = -L.angleAt a) :
    ∃ g s, Launch hn (L.leg a) M g s := by
  obtain ⟨θ,hθ,hs⟩ := h
  have hu := bearing_upper hn hK hm
  refine L.launch_of_shift hn ha M (InnerProductGeometry.angle_nonneg ..) ?_
    (hθ.options hn hK) hs
  rw [wedge,mul_div_assoc]
  linarith

theorem Label.copy_of_base (hn : 5 ≤ n) (hK : Regular n K) (L : Label n A)
    {a : ℕ} (ha : 0 < a) (ht : Through (L.leg a) 0)
    {M : Leg n} (hm : Trajectory K M 0) (hl : M.length 0 = L.len a)
    (h : ∃ θ, BaseRay n K L.chord θ ∧ |bearing M - θ| = -L.angleAt a) :
    ∃ g s, Copy (L.leg a) M g s := by
  obtain ⟨g,s,hs⟩ := L.launch_of_base hn hK ha hm h
  exact ⟨g,s,physical_copy hn hK L ha ht hm hl hs⟩

end Polygon.Transfer.Shear

