import Polygon.OrbitRouteVisible
import Polygon.OrbitWordParamConeArrivals
import Polygon.OrbitSpatialClear
import Polygon.OrbitSpatialCost

/-! # Actual arrival labels produce stationary-arc building blocks

This connects the reference-time Fourier inversion to the physical
reflection records. In the mesh specialization the terminal support
and the short-step speed bound supply the comparison-ball condition. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Shear Shear.Billiard
open Cone Cone.Slab
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n}
    {x y c : Plane} {t ρ : ℝ} {e : Bool} {j : ℤ}

def flightWord (i : Fin n) (e : Bool) (j : ℤ) := (imageWord i e j).reverse

lemma flightWord_short (i : Fin n) (e : Bool) (j : ℤ) : (flightWord i e j).length ≤ 2 := by
  rw [flightWord,List.length_reverse]
  exact imageWord_length ..

theorem arrival_arc (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (P : PatchFaces K z i (i+1) c ρ) (hd : Tail.Fan.delta z i < π/2)
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hx' : x ≠ point (i+1) z) (hy' : y ≠ point (i+1) z)
    (ht : 0 < t) (hb : dist x c + t < ρ) (hj : j ∈ arrivals (readings i x y z e) t) :
    let w := flightWord i e j
    dist (Path.iso z w y) x = t ∧
    ContactArc z K x (Path.iso z w y) (Path.iso z w.reverse x) y 1 t := by
  obtain ⟨hv,he⟩ := (mem_arrivals (x:=readings i x y z e) (sub_pos.mpr (G.gap i).2) j).mp hj
  have hx₀ := frame_nonzero z i hx'
  have hy₀ := frame_nonzero z i hy'
  have he' : dist (Path.iso z (flightWord i e j) y) x = t :=
    (closed_distance G i hd hx hy hx₀ hy₀ (e:=e) (j:=j) hv.le).symm.trans he
  refine ⟨he',?_⟩
  rw [←he']
  refine ContactArc.direct _ _ _ (flightWord_short ..) (he'.symm ▸ ht) ?_
  rw [dist_comm]
  apply visible_contacts H G P hd hx hy hx₀ hy₀ hv
  rwa [← flightWord,dist_comm x (Path.iso z _ _),he']

variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P)

theorem Mesh.arrival_arc (h₅ : 5 ≤ n) (hε : Y.ε ≤ P.radius)
    (a : Fin Y.A.count) (hx : x ∈ (body hn hR 0).pts) (hy : y ∈ (body hn hR 0).pts)
    (hx' : x ≠ tip (Y.A.edge a+1)) (hy' : y ≠ tip (Y.A.edge a+1))
    (hs : y ∈ Y.A.supports a) (hxy : dist x y ≤ P.t)
    (hj : j ∈ arrivals (readings (Y.A.edge a) x y 0 e) P.t) :
    let w := flightWord (Y.A.edge a) e j
    dist (Path.iso 0 w y) x = P.t ∧
    ContactArc (0 : space n) (body hn hR 0) x (Path.iso 0 w y) (Path.iso 0 w.reverse x) y 1 P.t := by
  have H := (Billiard.nearby hn hR).self_of_nhds
  have G := (normal_data hn hR).self_of_nhds
  have hd := ((eventually_obtuse h₅).self_of_nhds (Y.A.edge a)).2
  have hp := Y.fine.valid.self_of_nhds.patch G a
  have hb := Metric.mem_closedBall.mp (Y.fine.support a hs)
  exact Sectors.arrival_arc H G hp hd hx hy hx' hy' P.pos
    (by linarith [dist_triangle x y (Y.A.c a),P.short]) hj

end Polygon.Transfer.NormalForm.Sectors
