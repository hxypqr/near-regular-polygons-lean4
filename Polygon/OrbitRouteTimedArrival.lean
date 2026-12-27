import Polygon.OrbitRouteArrival

/-! # Time-reversed arrivals and enlarged intervals

Testing the comparison radius at the terminal patch suffices.
This recovers the speed bound directly from an arrival label, also
for a double time slot. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set OrbitMark
variable {n : ℕ} [NeZero n] {z : space n} {x y : Plane} {t : ℝ} {w : List (Fin n)}

lemma Contacts.reverse (h : Contacts z x y w t) : Contacts z y x w.reverse t := by
  induction h with
  | straight ht => exact .straight ((dist_comm ..).trans_le ht)
  | @hit p a q i l s t ha hs h ih =>
    rw [List.reverse_cons,add_comm]
    have he : Contacts z a p [i] s := by
      simpa only [zero_add] using
        Contacts.hit ha (show dist a a ≤ 0 by simp)
          (Contacts.straight (z:=z) ((dist_comm ..).trans_le hs))
    exact ih.append he

end Polygon.Transfer.Shear.Billiard

namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Shear Shear.Billiard
open Cone Cone.Slab
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n}
    {x y c : Plane} {t ρ : ℝ} {e : Bool} {j : ℤ}

lemma reverse_visible {δ : ℝ} (hd : δ ∈ Ioo 0 (π/2))
    (hx : Sector.azimuth x ∈ Icc 0 (π-δ)) (hy : Sector.azimuth y ∈ Icc 0 (π-δ))
    (h : visible (physicalRays δ x y e) j) (i : Fin n) :
    ∃ l, visible (physicalRays δ y x e) l ∧ imageWord i e l = (imageWord i e j).reverse := by
  rcases obtuse_closed hd hx hy h.le with ⟨rfl,hj⟩|⟨rfl,hj⟩
  · refine ⟨-j,?_,?_⟩
    · rw [visible,show angleAt (physicalRays δ y x false) (-j) =
        -angleAt (physicalRays δ x y false) j by
          simp only [angleAt,physicalRays,signedAngle,Bool.false_eq_true,if_false,Int.cast_neg]
          ring,abs_neg]
      exact h
    · rcases hj with rfl|rfl|rfl <;> norm_num [imageWord]
  · refine ⟨j,?_,?_⟩
    · rw [visible,show angleAt (physicalRays δ y x true) j =
        angleAt (physicalRays δ x y true) j by
          simp only [angleAt,physicalRays,signedAngle,if_true]
          ring]
      exact h
    · rcases hj with rfl|rfl <;> norm_num [imageWord]

theorem terminal_contacts (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (P : PatchFaces K z i (i+1) c ρ) (hd : Tail.Fan.delta z i < π/2)
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hx' : x ≠ point (i+1) z) (hy' : y ≠ point (i+1) z)
    (hb : dist y c + t < ρ) (hj : j ∈ arrivals (readings i x y z e) t) :
    let w := flightWord i e j
    dist (Path.iso z w y) x = t ∧ Contacts z x y w t := by
  obtain ⟨hv,he⟩ := (mem_arrivals (x:=readings i x y z e) (sub_pos.mpr (G.gap i).2) j).mp hj
  have hx₀ := frame_nonzero z i hx'
  have hy₀ := frame_nonzero z i hy'
  have he' : dist (Path.iso z (flightWord i e j) y) x = t :=
    (closed_distance G i hd hx hy hx₀ hy₀ (e:=e) (j:=j) hv.le).symm.trans he
  refine ⟨he',?_⟩
  obtain ⟨l,hv',hl⟩ := reverse_visible (e:=e) (j:=j) ⟨(G.gap i).1,hd⟩
    (closed_reading G i hx hx₀).1 (closed_reading G i hy hy₀).1 hv i
  have hw : dist y (Path.iso z (imageWord i e l).reverse x) = t := by
    rw [hl,←flightWord,dist_eq_norm,reverse_length,←dist_eq_norm,he']
  have hr := visible_contacts H G P hd hy hx hy₀ hx₀ hv' (by rwa [hw])
  rw [hw] at hr
  have h := hr.reverse
  rw [List.reverse_reverse,hl] at h
  exact h

variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P)

theorem Mesh.timed_arrival (h₅ : 5 ≤ n) (hε : Y.ε ≤ P.radius)
    (a : Fin Y.A.count) (hx : x ∈ (body hn hR 0).pts) (hy : y ∈ (body hn hR 0).pts)
    (hx' : x ≠ tip (Y.A.edge a+1)) (hy' : y ≠ tip (Y.A.edge a+1))
    (hs : y ∈ Y.A.supports a) (ht : 0 < t) (ht' : t < 2*P.radius)
    (hj : j ∈ arrivals (readings (Y.A.edge a) x y 0 e) t) :
    let w := flightWord (Y.A.edge a) e j
    dist (Path.iso 0 w y) x = t ∧ dist x y ≤ t ∧
    ContactArc (0 : space n) (body hn hR 0) x (Path.iso 0 w y) (Path.iso 0 w.reverse x) y 1 t := by
  have H := (Billiard.nearby hn hR).self_of_nhds
  have G := (normal_data hn hR).self_of_nhds
  have hd := ((eventually_obtuse h₅).self_of_nhds (Y.A.edge a)).2
  have hp := Y.fine.valid.self_of_nhds.patch G a
  have hb := Metric.mem_closedBall.mp (Y.fine.support a hs)
  obtain ⟨he,hc⟩ := terminal_contacts H G hp hd hx hy hx' hy' (by linarith) hj
  refine ⟨he,hc.direct_bound,?_⟩
  rw [←he] at ht hc ⊢
  exact .direct _ _ _ (flightWord_short ..) ht hc

end Polygon.Transfer.NormalForm.Sectors
