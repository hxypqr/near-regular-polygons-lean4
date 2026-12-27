import Polygon.OrbitWordParamConeSlotBeam

/-! # Global bounds and measurability for individual signed images -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}

open Spectral MeasureTheory

namespace Beam
variable {a b h p : ℝ} {L M : Beam N}



lemma signed_meas (L : Beam N) (l : Image) (W : Slab) (z : space N) (h t : ℝ) :
    Measurable (fun a : (Plane × Plane) × ℝ =>
      sign l * L.pulse l W z a.1.1 a.1.2 h a.2 t) :=
  measurable_const.mul (W.planar_meas (((Shear.Path.iso z _).continuous.measurable.comp
    measurable_fst.snd).dist measurable_fst.fst) measurable_snd h t)

lemma signed_cost (W : Slab) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L : Beam N, ∀ l : Image, ∀ z : space N,
      ∀ (x y : Plane) (h q t : ℝ),
        ‖sign l * L.pulse l W z x y h q t‖ ≤ M*(1+|q/h|) := by
  obtain ⟨M,hM,he⟩ := W.planar_cost
  refine ⟨M,hM,fun L l z x y h q t => ?_⟩
  have hs : ‖sign l‖ = 1 := by unfold sign; split <;> simp
  rw [norm_mul,hs,one_mul]
  exact he _ dist_nonneg h q t


end Beam

end Polygon.Transfer.NormalForm.Sectors
