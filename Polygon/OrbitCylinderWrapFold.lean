import Polygon.OrbitCylinderWrapFlow
import Polygon.OrbitCylinderWrapDirect

/-! # Folding any positive horizontal itinerary on the regular polygon -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray
open scoped Classical
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F : Room}
    {s u v x y z : ℝ} {i : Fin n} {R : Plane → Plane → Prop}

theorem double_fold (hn : 5 ≤ n) (hK : Regular n K) : DoubleFold n K := by
  intro P j a F u x y i hF hu hi hj ha h₀ hx hc
  subst j a u
  obtain ⟨s,b,v,m,hs,hv,hb,he,hr⟩ := route hn hx (hc.2 _ (List.mem_cons_self ..))
  obtain ⟨d,G,w,l,hG,hp,hw,hl,hd,hz,hr'⟩ := ready hn hs hF hi hu hb he hr x y
  by_cases h : P.more = [] ∧ l = 0
  · obtain ⟨ht,rfl⟩ := h
    rw [turns] at hd
    rw [← hd] at hv
    have hx' : x = width n P.first.j := by simpa [ht] using hc.1
    have ht' : P.first.ends := by simpa [ht] using P.terminal
    rw [Arrives,if_pos ht'] at hv
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at hz
    obtain ⟨L,hi',h₁,h₂⟩ := direct hn hG hp hx hx' hv hz
    exact ⟨L,hi',.inl h₁,by rw [h₂];exact hl⟩
  · obtain ⟨k,r,ht⟩ := flow hn (regular (by omega) hK) hx P.first P.more
      P.joins hc.2 P.terminal hs hG hw.le hd hv (fun h₁ => .inr fun h₂ =>
        h ⟨h₁,h₂⟩) hr' hz
    rw [hp,← hc.1,div_self hx.ne'] at ht
    obtain ⟨L,hi',hv',hL⟩ := physical_of_trip ((hG.aligned hn i x y).ne hx) ht
    exact ⟨L,hi',.inr hL,by rw [hv'];exact hl⟩

end Polygon.Transfer.Shear.Axis.Strips.Wrap
