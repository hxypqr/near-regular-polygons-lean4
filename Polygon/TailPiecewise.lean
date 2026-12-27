import Polygon.TailPiece
import Polygon.TailSmoothTransport

/-! # Recovering the two bilinear forms from first derivatives on the cells
The fields X and Y below represent the two moved derivatives evaluated
on a reference triangle, before the transpose of the Jacobian acts. -/
noncomputable section
namespace Polygon.Tail.Physical
open OrbitMark OrbitFactor MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {K R : Body}

def diff (u : H K) (r : Fin 2) : M :=
  let coord : Strict.Vector →L[ℝ] M := (EuclideanSpace.proj r).compLpL 2 volume
  coord u.val.val

def splitMass (s : Set Plane) (u v : H K) : ℝ :=
  ∫ t in s, embed K v t * embed K u t

def splitEnergy (s : Set Plane) (u v : H K) : ℝ :=
  (∫ t in s, diff v 0 t * diff u 0 t) +
  (∫ t in s, diff v 1 t * diff u 1 t)

omit [NeZero n] in
def Partitions (K : Body) (s : Fin n → Set Plane) : Prop :=
  ∀ u v : H K, ⟪v,u⟫ = ∑ i, splitEnergy (s i) u v ∧
    ⟪embed K v,embed K u⟫ = ∑ i, splitMass (s i) u v

def chain (p : space n) (i : Fin n) (f : H K × H R) : Prop :=
  (∀ᵐ t ∂volume.restrict (cell i),
    restrict i (embed R f.2) t = embed K f.1 (Fan.forward p i t)) ∧
  ∃ x y : OnCell i,
    (∀ᵐ t ∂volume.restrict (cell i), x t = diff f.1 0 (Fan.forward p i t)) ∧
    (∀ᵐ t ∂volume.restrict (cell i), y t = diff f.1 1 (Fan.forward p i t)) ∧
    derivative R i 0 f.2 = (1 + Fan.component i 0 0 p) • x + Fan.component i 1 0 p • y ∧
    derivative R i 1 f.2 = Fan.component i 0 1 p • x + (1 + Fan.component i 1 1 p) • y

set_option maxHeartbeats 900000 in
lemma local_forms (hn : 3 ≤ n) {p : space n} {i : Fin n} (hj : 0 < jac p i)
    {f g : H K × H R} (hf : chain p i f) (hg : chain p i g) :
    splitEnergy (Fan.moved p i) f.1 g.1 = splitEnergy (cell i) f.2 g.2 +
      increment (derivative R i 0) (derivative R i 1) p i f.2 g.2 ∧
    splitMass (Fan.moved p i) f.1 g.1 = splitMass (cell i) f.2 g.2 +
      (jac p i - 1) * ⟪restrict i (embed R g.2), restrict i (embed R f.2)⟫ := by
  obtain ⟨hm,x,y,hx,hy,h₁,h₂⟩ := hf
  obtain ⟨hm',w,z,hw,hz,h₃,h₄⟩ := hg
  constructor
  · unfold splitEnergy
    rw [on_moved hn hj _ _ w x hw hx,on_moved hn hj _ _ z y hz hy,
      ← inner_restrict i,← inner_restrict i,← mul_add]
    change _ = (⟪derivative R i 0 g.2,derivative R i 0 f.2⟫ +
      ⟪derivative R i 1 g.2,derivative R i 1 f.2⟫) + _
    unfold increment
    rw [h₁,h₂,h₃,h₄]
    exact algebra (1 + Fan.component i 0 0 p) (Fan.component i 0 1 p) (Fan.component i 1 0 p)
      (1 + Fan.component i 1 1 p) (jac p i) rfl hj.ne' w z x y
  · unfold splitMass
    rw [on_moved hn hj _ _ _ _ hm' hm,← inner_restrict i]
    ring

end Polygon.Tail.Physical
