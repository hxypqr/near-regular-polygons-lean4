import Polygon.OrbitRecoverArm

/-! # Either of the two adjacent charts at a marked wall hit may be used -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical Fin.CommRing
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}
open Shear Shear.Billiard Ray
open HexCurve (glue)

namespace FamilyCurve
variable {p q x y v : Plane} {a b c s t : ℝ} {f g : ℝ → Plane}
    {u l : List (Fin n)} (H : Arena (0 : space n) R) {i : Fin n}

include H in
theorem Recorded.switch (hp : p ∈ frontier R.pts) (hq : q ∈ R.pts.extremePoints ℝ)
    (hf : Recorded R q (u++l) p v t f)
    (hx : x ∈ edge 0 i) (he : Path.iso 0 u x = line p v s) :
    (u = [] ∧ p = x) ∨
      ∃ u' l', u++l = u'++l' ∧ ∀ y, Path.iso 0 u' y = Path.iso 0 u (reflectSide i 0 y) := by
  induction u generalizing p v t f s with
  | nil =>
    change x = line p v s at he
    subst x
    have h₀ := H.member hx
    have h₁ := (H.edge_mem hx).2
    cases l with
    | nil =>
      obtain ⟨hf',he',_⟩ := hf
      obtain ⟨hs,ht⟩ := time_on_flight H hp hf' h₀
      rcases hs.eq_or_lt with rfl|hs
      · exact .inl ⟨rfl,by simp [line]⟩
      rcases ht.eq_or_lt with rfl|ht
      · exact (disjoint_left.mp (H.no_vertex i) hx (he'.symm ▸ hq)).elim
      exact (h₁ (hf'.inside s ⟨hs,ht⟩)).elim
    | cons j l =>
      obtain ⟨a,g,ha,hj,_,_⟩ := hf
      obtain ⟨hs,ht⟩ := time_on_flight H hp ha h₀
      rcases hs.eq_or_lt with rfl|hs
      · exact .inl ⟨rfl,by simp [line]⟩
      have hh : s = a := ht.eq_or_lt.resolve_right (fun h => h₁ (ha.inside s ⟨hs,h⟩))
      subst s
      have hij : i = j := H.table.unique hx hj
      subst j
      exact .inr ⟨[i],l,rfl,fun _ => rfl⟩
  | cons j u ih =>
    obtain ⟨a,g,ha,hj,hg,rfl⟩ := hf
    have he' : Path.iso 0 u x = line (line p v a) (reflect 0 j v) (s-a) := by
      rw [←reflect_shift 0 hj,←he]
      exact (bounce_twice _ _ _).symm
    right
    rcases ih (H.edge_mem hj) hg he' with ⟨rfl,hh⟩|⟨u',l',hw,hy⟩
    · subst x
      have hij : i = j := H.table.unique hx hj
      subst j
      exact ⟨[],i::l,rfl,fun y => (bounce_twice _ _ _).symm⟩
    exact ⟨j::u',l',congrArg (List.cons j) hw,fun y => congrArg (reflectSide j 0) (hy y)⟩

theorem Along.switch {M : Leg n} (hf : Along R M f) (hn : 3 ≤ n) (hR : Regular n R)
    (hx : x ∈ edge 0 i) (hm : M.word = u++l)
    (he : Path.iso 0 u x = line (tip M.start) (outgoing M) (s/M.length 0)) :
    ∃ u' l', M.word = u'++l' ∧ ∀ y, Path.iso 0 u' y = Path.iso 0 u (reflectSide i 0 y) := by
  obtain ⟨g,hg,rfl⟩ := hf
  rw [hm] at hg ⊢
  have h := regular hn hR
  refine (Recorded.switch h (h.vertex_frontier _) (h.vertex _) hg hx he).resolve_left ?_
  rintro ⟨_,rfl⟩
  exact disjoint_left.mp (h.no_vertex i) hx (h.vertex _)

end FamilyCurve
end Polygon.Transfer.NormalForm.Sectors
