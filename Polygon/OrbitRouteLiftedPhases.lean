import Polygon.OrbitRouteFullSweep
import Polygon.OrbitRoutePacketPhase

/-! # Packet phase bounds without an interior-center condition

The input and terminal polar charts may each use one extra reflection.
The travel bound already budgets for both letters. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Set Real OrbitMark Transfer.Ray Metric Hexagon.Packet.Spectral
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p x ξ : Plane} {i : Fin n} {r a B t κ : ℝ}
    {u : FilterMask} {D : ℕ → ℝ}

def Transport (z : space n) (K : Body) (r a t : ℝ) (x ξ : Plane) :=
  ∃ (c : List (Fin n)) (q d : Plane), Lift z K x ξ c q d ∧
  ∃ (w : List (Fin n)) (y v : Plane), PhysicalSweep z K q d t w y v ∧
    (w.length:ℝ) ≤ 2+(8/3)*t ∧
    (∀ s ∈ Icc 0 t, ∃ (f l : List (Fin n)) (p e : Plane), w = f ++ l ∧
      PhysicalSweep z K q d s f p e ∧
      FlatDisk z K p (min r 1*a/64) ∧ ∀ j, (r+s)*a/16 ≤ dist p (point j z)) ∧
    ∀ (b : List (Fin n)), b.length ≤ 1 → ∀ p : Plane, dist y p ≤ r*a/32 →
      ∀ j : Fin n, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*a/32 < ‖fderiv ℝ (phase y (‖ξ‖ • v) (Path.iso z b (point j z)) η) p‖

theorem Packet.transport (Q : Packet z i B r a x ξ) (H : NearTable z K)
    (hp : p ∈ K.pts) (hx : dist p x < min r 1 * a/64) (ht : t ∈ Icc 0 B) :
    Transport z K r a t x ξ := by
  obtain ⟨c,q,d,J⟩ := Q.lift H (ht.1.trans ht.2) hp hx
  obtain ⟨w,y,v,hw⟩ := Q.lifted_passage H J ht
  have hl := H.count hw.sweep.run
  rw [J.direction,mul_one] at hl
  refine ⟨c,q,d,J,w,y,v,hw,hl,?_,?_⟩
  · intro s hs
    obtain ⟨f,l,p,e,hf,hp⟩ := hw.prefix hs.1 hs.2
    have hh := Q.lifted_clearance H J hp.sweep (hs.2.trans ht.2)
    refine ⟨f,l,p,e,hf,hp,?_,hh⟩
    have h₀ := Q.radius
    have ha := Q.width.1
    apply H.flat_disk hp.ends (mem_ball_self (by positivity))
    · linarith [mul_le_mul_of_nonneg_right (min_le_right r 1) ha.le,Q.width.2]
    intro j
    have h₁ : min r 1 ≤ r+s := (min_le_left r 1).trans (le_add_of_nonneg_right hs.1)
    linarith [hh j,mul_le_mul_of_nonneg_right h₁ ha.le,show 0 < min r 1 * a by positivity]
  intro b hb p hp j η hη
  obtain ⟨hn,he⟩ := Q.lifted_terminal H J hw.sweep ht.2 hb j hp (norm_pos_iff.mpr Q.nonzero) hη
  rw [phase_norm hn]
  exact he

theorem Screen.lifted (hu : Screen z i B a D u) (H : NearTable z K)
    (ht : t ∈ Icc 0 B) (hr : 0 < r) (ha : a ∈ Ioc (0:ℝ) 1)
    (hp : p ∈ K.pts) (hd : r ≤ dist p (point (i+1) z)) (he : u.f p ≠ 1)
    (hx : dist p x ≤ min r 1*a/512) (ξ : Plane) (hκ : 0 < κ) :
    (κ*a/128 < ‖fderiv ℝ (phase x ξ (point (i+1) z) (-κ)) p‖ ∧
      ‖ξ‖ - κ ≤ ‖fderiv ℝ (phase x ξ (point (i+1) z) (-κ)) p‖) ∨
    (κ/2 < ‖ξ‖ ∧ Transport z K (r/2) a t x ξ) := by
  have hh : dist p x ≤ r*a/512 := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left r 1) ha.1.le]
  rcases lt_or_ge (κ*a/64) (dist ξ (κ • unitDir (x-point (i+1) z))) with h|h
  · rw [phase_norm (dist_pos.mp (hr.trans_le hd)),neg_smul,← sub_eq_add_neg]
    exact .inl (initial_gradient hr ha hd hh hκ h)
  obtain ⟨hm,hq⟩ := packet hr ha hd (hu.away p he)
    (x:=x) (by linarith [mul_pos hr ha.1]) hκ h
  have hl : min r 1 ≤ 2 * min (r/2) 1 := by
    rcases min_choice (r/2) 1 with h|h <;>
      rw [h] <;> linarith [min_le_left r (1:ℝ),min_le_right r (1:ℝ)]
  refine .inr ⟨hm,hq.transport H hp ?_ ht⟩
  linarith [mul_le_mul_of_nonneg_right hl ha.1.le,mul_pos (lt_min hr zero_lt_one) ha.1]

end Polygon.Transfer.Shear.Billiard.Angular
