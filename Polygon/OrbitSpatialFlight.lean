import Polygon.OrbitSpatialFront
import Polygon.OrbitSpatialSubdivision

/-! # The finite travel-time test at the reference polygon -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor
variable {N : ℕ} [NeZero N] {x y : Plane} {i : Fin N} {t : ℝ}

/-- A single passage via the tip, or a straight segment after unfolding
zero, one, or two reflections. -/
def Flight (i : Fin N) (x y : Plane) (t : ℝ) :=
  cornerTime 0 i x y = t ∨ wallTime 0 i x y t

def lengths (i : Fin N) (x y : Plane) : Finset ℝ :=
  insert (cornerTime 0 i x y)
    ((wallWords i).image (fun w => dist (Shear.Path.iso 0 w y) x))

lemma flight_iff : Flight i x y t ↔ t ∈ lengths i x y := by
  simp only [Flight,wallTime,lengths,Finset.mem_insert,Finset.mem_image]
  rw [eq_comm (a:=t)]

def tip (i : Fin N) := point i (0:space N)

/-- The forbidden travel times are taken over every pair of reference
vertices and every sector label. Zero distances are harmless. -/
def tipTimes (N : ℕ) [NeZero N] : Finset ℝ :=
  Finset.univ.biUnion fun i : Fin N =>
    Finset.univ.biUnion fun j : Fin N =>
      Finset.univ.biUnion fun k : Fin N => lengths i (tip j) (tip k)

lemma tipTime_mem {j k : Fin N} (H : Flight i (tip j) (tip k) t) :
    t ∈ tipTimes N := by
  simp only [tipTimes, Finset.mem_biUnion,Finset.mem_univ,true_and]
  exact ⟨i,j,k,flight_iff.mp H⟩

theorem split_tips (h₅ : 5 ≤ N) (hn : 3 ≤ N) {R : Body} (hR : Regular N R)
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t < δ ∧ P.t ∉ tipTimes N := by
  let B := (tipTimes N).erase 0
  have ho : IsOpen ((↑B : Set ℝ)ᶜ) := B.finite_toSet.isClosed.isOpen_compl
  have hz : (0:ℝ) ∈ ((↑B : Set ℝ)ᶜ) := Finset.notMem_erase 0 _
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  obtain ⟨P,hp⟩ := subdivisions h₅ hn hR hL (lt_min hδ hd)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
  refine ⟨P,h₁,fun he => h (a:=P.t) ?_ (Finset.mem_erase.mpr ⟨P.pos.ne',he⟩)⟩
  rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos P.pos]

end Polygon.Transfer.NormalForm.Sectors
