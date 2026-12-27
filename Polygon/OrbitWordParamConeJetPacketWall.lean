import Polygon.OrbitWordParamConeJetPacketOdd

/-! # Phase removal commutes with reflection at a wall through the tip -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Wall
open Real Set Filter Topology Metric MeasureTheory OrbitMark Tail.Fan CornerRate Cone Cone.Slab
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n} {x y : Plane}
    {T d h p : ℝ} {W : Slab} {V : Bool → Set Rays}


def strippedLeft (W : Slab) (z : space n) (i : Fin n) (e f : Bool) (h p t : ℝ)
    (y x : Plane) :=
  (phase (p*dist x (point (i+1) z)/h))⁻¹ * full W z i e f x y h p t

def strippedRight (W : Slab) (z : space n) (i : Fin n) (e f : Bool) (h p t : ℝ)
    (x y : Plane) :=
  (phase (p*dist y (point (i+1) z)/h))⁻¹ * full W z i e f x y h p t

lemma stripped_odd (G : Tail.Fan.NormalData K z) (W : Slab) (i : Fin n)
    (e f : Bool) (h p t : ℝ) (x y : Plane) :
    strippedLeft W z i e f h p t y (mirror z i e x) = -strippedLeft W z i e f h p t y x ∧
    strippedRight W z i e f h p t x (mirror z i f y) = -strippedRight W z i e f h p t x y := by
  simp only [strippedLeft,strippedRight,full_left G,full_right G,←point_lens,mirror_norm G,mul_neg,and_self]

private lemma carrier_eq (a b : ℝ) (u : ℂ) :
    (phase a)⁻¹*u = phase b*((phase (a+b))⁻¹*u) := by
  rw [phase_add,mul_inv_rev,mul_assoc,← mul_assoc (phase b),mul_inv_cancel₀
    (show phase b ≠ 0 from Complex.exp_ne_zero _),one_mul]

theorem stripped_smooth {e f : Bool} {t : ℝ}
    (hs : ContDiffAt ℝ ∞ (amp W z i e f h p t) (x,y)) :
    ContDiffAt ℝ ∞ (strippedLeft W z i e f h p t y) x ∧
    ContDiffAt ℝ ∞ (strippedRight W z i e f h p t x) y := by
  let F := amp W z i e f h p t
  have hl : strippedLeft W z i e f h p t y =
      fun u => phase (p/h*(dist y (point (i+1) z)-t)) * F (u,y) := by
    funext u
    rw [strippedLeft]
    dsimp only [F,amp,cornerTime]
    rw [show p/h*(dist u (point (i+1) z)+dist y (point (i+1) z)-t) =
      p*dist u (point (i+1) z)/h+p/h*(dist y (point (i+1) z)-t) by ring]
    exact carrier_eq _ _ _
  have hr : strippedRight W z i e f h p t x =
      fun u => phase (p/h*(dist x (point (i+1) z)-t)) * F (x,u) := by
    funext u
    rw [strippedRight]
    dsimp only [F,amp,cornerTime]
    rw [show p/h*(dist x (point (i+1) z)+dist u (point (i+1) z)-t) =
      p*dist u (point (i+1) z)/h+p/h*(dist x (point (i+1) z)-t) by ring]
    exact carrier_eq _ _ _
  rw [hl,hr]
  exact ⟨contDiffAt_const.mul (hs.comp x (f:=fun u => (u,y)) (contDiffAt_id.prodMk contDiffAt_const)),
    contDiffAt_const.mul (hs.comp y (f:=fun u => (x,u)) (contDiffAt_const.prodMk contDiffAt_id))⟩

def foldedSupport (z : space n) (i : Fin n) (e : Bool) (K : Body) (U : Set Plane) :=
  U ∩ K.pts ∪ mirror z i e ⁻¹' (U ∩ K.pts)

end Polygon.Transfer.NormalForm.Sectors.Wall
