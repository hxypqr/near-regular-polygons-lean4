import Polygon.OrbitRouteLiftPacket

/-! # Continuing rays after the initial change of chart -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p q x y ξ v u : Plane} {i j : Fin n} {r a B t : ℝ} {c w : List (Fin n)}

theorem NearTable.safe_sweep (H : NearTable z K) (hd : Departure z K p v)
    (hv : ‖v‖ = 1) (ht : 0 ≤ t)
    (hsafe : ∀ {s : ℝ} {w y u}, Sweep z K p v s w y u → s ≤ t → ∀ j, y ≠ point j z) :
    ∃ w y u, PhysicalSweep z K p v t w y u := by
  classical
  by_contra hout
  have hu (k : ℕ) : ∃ (w : List (Fin n)) (s : ℝ) (q d : Plane),
      w.length = k ∧ s ∈ Icc 0 t ∧ Departure z K q d ∧
      ∀ {b : ℝ} {l : List (Fin n)} {y u : Plane}, PhysicalSweep z K q d b l y u →
        PhysicalSweep z K p v (s+b) (w++l) y u := by
    induction k with
    | zero => exact ⟨[],0,p,v,rfl,⟨le_rfl,ht⟩,hd,fun h => by simpa using h⟩
    | succ k ih =>
      obtain ⟨w,s,q,d,hl,hs,hd,h⟩ := ih
      have ht' := sub_nonneg.mpr hs.2
      have he : line q d (t-s) ∉ K.pts := by
        intro he
        have hv := h (.straight ht' hd.1 (H.straight_inside hd he) he)
        rw [add_sub_cancel] at hv
        exact hout ⟨_,_,_,hv⟩
      obtain ⟨b,hb,hf⟩ := H.first_exit hd ht' he
      have hq : line q d b ∈ K.pts := by
        simpa only [K.compact.isClosed.closure_eq] using hf.ends.1
      have hprefix := h (.straight hf.pos.le hd.1 hf.inside hq)
      have hst : s+b ≤ t := by linarith
      obtain ⟨j,hj⟩ := H.frontier_side hf.ends (hsafe hprefix.sweep hst)
      refine ⟨w++[j],s+b,_,_,by simp [hl],⟨add_nonneg hs.1 hf.pos.le,hst⟩,
        H.reflect_departure hf hj,?_⟩
      intro r l y u htail
      rw [add_assoc,List.append_assoc,List.singleton_append]
      exact h (.step hf hd.1 hj (by rwa [add_sub_cancel_left]))
  obtain ⟨k,hk⟩ := exists_nat_gt (2+(8/3)*t)
  obtain ⟨w,s,q,d,hl,hs,hd',hh⟩ := hu k
  have he : line q d 0 ∈ K.pts := by simpa [line] using hd'.1
  have h := (hh (.straight (t:=0) le_rfl hd'.1 (H.straight_inside hd' he) he)).sweep.run
  rw [List.append_nil,add_zero,hv,mul_one] at h
  have hh' := H.count h
  rw [hl] at hh'
  linarith [hs.2]

namespace Angular.Packet
variable (Q : Packet z i B r a x ξ) (H : NearTable z K) (J : Lift z K x ξ c p v)
include Q H J

theorem lifted_clearance (hw : Sweep z K p v t w y u) (ht : t ≤ B) (j : Fin n) :
    (r+t)*a/16 ≤ dist y (point j z) := by
  have hh := J.developed_tip hw H ht (e:=[]) (by simp) (i+1) j
  rw [List.append_nil] at hh
  have hd := (Q.free_separation hw.nonnegative hh).1
  rwa [← J.endpoint hw,IsometryEquiv.dist_eq] at hd

theorem lifted_passage (ht : t ∈ Icc 0 B) :
    ∃ w y u, PhysicalSweep z K p v t w y u := by
  apply H.safe_sweep J.start J.direction ht.1
  intro s w y u hw hs j
  have hr := Q.radius
  have ha := Q.width.1
  have h₀ := hw.nonnegative
  exact dist_pos.mp (lt_of_lt_of_le (by positivity) (Q.lifted_clearance H J hw (hs.trans ht.2) j))

theorem lifted_terminal (hw : Sweep z K p v t w y u) (ht : t ≤ B)
    {e : List (Fin n)} (he : e.length ≤ 1) (j : Fin n) {q : Plane}
    (hq : dist y q ≤ r*a/32) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η) :
    q ≠ Path.iso z e (point j z) ∧
      κ*a/32 < ‖κ • u + η • unitDir (q - Path.iso z e (point j z))‖ := by
  have hh := J.developed_tip hw H ht he (i+1) j
  have hd := (Q.free_separation hw.nonnegative hh).2 (Path.iso z (c++w) q)
    (by rwa [← J.endpoint hw,IsometryEquiv.dist_eq]) κ η hκ hη
  rw [Path.iso_append z (c++w) e] at hd
  refine ⟨fun h => hd.1 (by rw [h];rfl),?_⟩
  rw [← (Path.iso z (c++w)).toRealLinearIsometryEquiv.norm_map
    (κ • u + η • unitDir (q - Path.iso z e (point j z))),
    map_add,map_smul,map_smul,J.velocity hw,radial_transport]
  exact hd.2

end Angular.Packet
end Polygon.Transfer.Shear.Billiard
