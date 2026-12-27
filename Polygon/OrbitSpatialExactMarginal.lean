import Polygon.OrbitSpatialExactPack
import Polygon.OrbitWordParamStationary

/-! # The two-dimensional stationary set of the developed longitudinal model -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory Hexagon.Packet
variable {k : ℕ} {h : ℝ} {a : Variables k → ℂ}

def axis (k : ℕ) (r : ℝ × ℝ) : Variables k := ((fun _ => r.1,fun _ => r.2),0)

theorem axis_coordinates (r : ℝ × ℝ) : coordinates k (axis k r) = (r,0) := by
  rw [axis,coordinates_apply]
  refine Prod.ext rfl ?_
  change diagonal k (assemble k (0,fun i => gaps k (fun _ => r.1) i.succ,
    fun i => offsets k (fun _ => r.2) i.succ)) = 0
  have he : assemble k (0,fun i => gaps k (fun _ => r.1) i.succ,
      fun i => offsets k (fun _ => r.2) i.succ) = 0 := by
    ext i
    rcases i with i | i | i
    · rfl
    · exact (gaps_succ (fun _ => r.1) i).trans (sub_self _)
    · exact (offsets_succ (fun _ => r.2) i).trans (sub_self _)
  rw [he,map_zero]

theorem common_coords (v : Variables k) : (coordinates k v).2 = 0 ↔
    v = axis k (v.1.1 0,v.1.2 0) := by
  constructor
  · intro hv
    apply (coordinates k).injective
    rw [axis_coordinates]
    exact Prod.ext (by rw [coordinates_apply]) hv
  intro hv
  exact (congrArg Prod.snd ((congrArg (coordinates k) hv).trans (axis_coordinates _)))

def marginal (a : Variables k → ℂ) (v : V k) :=
  ∫ r : ℝ × ℝ, a ((coordinates k).symm (r,v))

theorem marginal_zero (a : Variables k → ℂ) :
    marginal a 0 = ∫ r, a (axis k r) := by
  apply integral_congr_ae
  filter_upwards with r
  rw [← axis_coordinates,MeasurableEquiv.symm_apply_apply]

def energy (v : Variables k) := (∑ i, v.2 i ^ 2)/2 + pair v.1.1 v.1.2

theorem energy_coordinates (v : Variables k) : Q (coordinates k v).2 = energy v :=
  coordinates_Q v.1.1 v.1.2 v.2

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
