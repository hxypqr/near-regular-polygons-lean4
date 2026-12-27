import Polygon.OrbitWordParamConeSlotPlane
import Polygon.OrbitWordParamConeLineTransmit
import Polygon.OrbitWordParamConeSiteMeas
import Polygon.OrbitHexWaveSommerfeldSlotBare

/-! # A direct leg of a retarded slot, with signed geometrical images -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}


open Spectral MeasureTheory

structure Beam (N : ℕ) where
  edge : Fin N
  start : Plane
  stop : Plane
  time : ℝ

namespace Beam
variable (L : Beam N)

def Ordinary : Prop :=
  L.start ≠ point (L.edge+1) 0 ∧ L.stop ≠ point (L.edge+1) 0 ∧
    0 < L.time ∧ cornerTime 0 L.edge L.start L.stop ≠ L.time

def actual (W : Slab) (z : space N) (x y : Plane) (h p t : ℝ) :=
  Temporal.bare W (Tail.Fan.delta z L.edge) (centerFrame z L.edge x)
    (centerFrame z L.edge y) h t p

abbrev Image := Σ _ : Bool, ℤ
def images := Finset.univ.sigma (routes L.edge L.start L.stop L.time)
def label (l : Image) : Reflection N := ⟨L.edge,l.1,l.2⟩
def sign (l : Image) : ℂ := if l.1 then -1 else 1
def pulse (l : Image) (W : Slab) (z : space N) (x y : Plane) (h p t : ℝ) : ℂ :=
  W.planar (trail L.edge z x y l.1 l.2) h p t
def model (W : Slab) (z : space N) (x y : Plane) (h p t : ℝ) : ℂ :=
  ∑ l ∈ L.images, sign l * L.pulse l W z x y h p t

lemma pulse_time (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (ho : L.Ordinary) (hx : L.start ∈ K.pts) (hy : L.stop ∈ K.pts)
    {l : Image} (hl : l ∈ L.images) : trail L.edge 0 L.start L.stop l.1 l.2 = L.time :=
  (route_data h₅ G hx hy ho.1 ho.2.1 ho.2.2.1 _ _ (Finset.mem_sigma.mp hl).2).1

lemma model_eq (W : Slab) (z : space N) (x y : Plane) (h p t : ℝ) :
    L.model W z x y h p t =
      W.planePair (routes L.edge L.start L.stop L.time) (trail L.edge z x y) h p t := by
  simp only [model,images,Finset.sum_sigma,Fintype.sum_bool,pulse,sign,planePair,planeSum,
    planar_phase,if_true,Bool.false_eq_true,if_false,neg_mul,one_mul,Finset.sum_neg_distrib]
  ring

lemma actual_eq (W : Slab) (z : space N) (x y : Plane) (h p t : ℝ) :
    L.actual W z x y h p t = wallKernel W L.edge z x y h p t :=
  Temporal.bare_eq _ _ _ _ _ _ _

variable {Ω : Type} [MeasurableSpace Ω] {u v : Ω → Plane}

lemma actual_meas (W : Slab) (G : Tail.Fan.NormalData K z)
    (hu : Measurable u) (hv : Measurable v) (h p t : ℝ) :
    Measurable (fun a => L.actual W z (u a) (v a) h p t) := by
  simp_rw [actual_eq]
  exact W.physical_meas (G.gap _) ((center_cont z _).measurable.comp hu)
    ((center_cont z _).measurable.comp hv) measurable_const h t

lemma pulse_meas (l : Image) (W : Slab) (z : space N)
    (hu : Measurable u) (hv : Measurable v) (h p t : ℝ) :
    Measurable (fun a => L.pulse l W z (u a) (v a) h p t) :=
  W.planar_meas (((Shear.Path.iso z _).continuous.measurable.comp hv).dist hu)
    measurable_const h t

lemma model_meas (W : Slab) (z : space N)
    (hu : Measurable u) (hv : Measurable v) (h p t : ℝ) :
    Measurable (fun a => L.model W z (u a) (v a) h p t) :=
  Finset.measurable_sum _ (fun l _ => measurable_const.mul (L.pulse_meas l W z hu hv h p t))

end Beam

end Polygon.Transfer.NormalForm.Sectors
