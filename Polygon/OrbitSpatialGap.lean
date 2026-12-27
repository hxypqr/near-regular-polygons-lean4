import Polygon.OrbitSpatialFlight

/-! # Separation of consecutive cuts from the corner set -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Metric Tail.Fan OrbitMark OrbitFactor
variable {N : ℕ} [NeZero N] {x y : Plane} {i : Fin N} {t : ℝ}

theorem flight_closed (i : Fin N) (t : ℝ) :
    IsClosed {z : Plane × Plane | Flight i z.1 z.2 t} := by
  have hc : IsClosed {z : Plane × Plane | cornerTime 0 i z.1 z.2 = t} :=
    isClosed_eq (by unfold cornerTime; fun_prop) continuous_const
  apply hc.union
  change IsClosed {z : Plane × Plane | ∃ w ∈ wallWords i,
    dist (Shear.Path.iso 0 w z.2) z.1 = t}
  rw [show {z : Plane × Plane | ∃ w ∈ wallWords i, dist (Shear.Path.iso 0 w z.2) z.1 = t} =
      ⋃ w ∈ wallWords i, {z : Plane × Plane | dist (Shear.Path.iso 0 w z.2) z.1 = t} by
    ext z; simp]
  apply isClosed_biUnion_finset
  intro w _
  exact isClosed_eq (((Shear.Path.iso 0 w).continuous.comp continuous_snd).dist
    continuous_fst) continuous_const

def InteriorCut (N : ℕ) [NeZero N] (r : ℝ) (x : Plane) :=
  ∀ i : Fin N, r < dist x (tip i)

lemma interiorCut_open (N : ℕ) [NeZero N] (r : ℝ) :
    IsOpen {x | InteriorCut N r x} := by
  simp only [InteriorCut,setOf_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const
    (continuous_id.dist continuous_const)

theorem tip_gap (ht : t ∉ tipTimes N) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i : Fin N) x y, Flight i x y t →
      InteriorCut N r x ∨ InteriorCut N r y := by
  have h (i j k : Fin N) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x y : Plane, dist x (tip j) ≤ r →
      dist y (tip k) ≤ r → ¬ Flight i x y t := by
    have ho := (flight_closed i t).isOpen_compl
    obtain ⟨d,hd,hm⟩ := Metric.mem_nhds_iff.mp
      (ho.mem_nhds (x:=(tip j,tip k)) (fun he => ht (tipTime_mem he)))
    filter_upwards [gt_mem_nhds hd] with r hr x y hx hy
    exact hm (a:=(x,y)) (mem_ball.mpr (by rw [Prod.dist_eq]; exact (max_le hx hy).trans_lt hr))
  have hu := (eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr (h i j)).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨r,hr,hh⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and hu).exists
  refine ⟨r,hr,fun i x y he => ?_⟩
  by_contra! h'
  unfold InteriorCut at h'
  push Not at h'
  obtain ⟨⟨j,hj⟩,k,hk⟩ := h'
  exact hh i j k x y hj hk he

end Polygon.Transfer.NormalForm.Sectors
