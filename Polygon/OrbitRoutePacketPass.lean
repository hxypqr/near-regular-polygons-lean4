import Polygon.OrbitRouteContinue
import Polygon.OrbitRouteBearingWindows

/-! # Propagation alternative between two strict angular factors

Either the initial radial momentum is mismatched, with an explicit
gradient estimate on the packet disk, or the entire physical passage
exists and its terminal momentum is mismatched in every target cone. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Set Real OrbitMark Transfer.Ray Hexagon.Packet.Spectral
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i : Fin n} {u : FilterMask}
    {D : ℕ → ℝ} {x ξ p q : Plane} {B a r t κ : ℝ}

lemma initial_gradient (hr : 0 < r) (ha : a ∈ Ioc (0:ℝ) 1)
    (hp : r ≤ dist p q) (hx : dist p x ≤ r*a/512) (hκ : 0 < κ)
    (hξ : κ*a/64 < dist ξ (κ • unitDir (x-q))) :
    κ*a/128 < ‖ξ - κ • unitDir (p-q)‖ ∧ ‖ξ‖ - κ ≤ ‖ξ - κ • unitDir (p-q)‖ := by
  have h₀ := hr.trans_le hp
  have h₁ : 0 < dist x q := by
    linarith [dist_triangle p x q,mul_le_mul_of_nonneg_left ha.2 hr.le]
  have hn := unit_norm (sub_ne_zero.mpr (dist_pos.mp h₀))
  have hd := radial_error (show 0 < ‖p-q‖ by rwa [← dist_eq_norm]) hn
    (sub_ne_zero.mpr (dist_pos.mp h₁))
  rw [radial,dist_sub_right,← dist_eq_norm] at hd
  have hl : dist (unitDir (p-q)) (unitDir (x-q)) ≤ a/256 := by
    apply le_of_mul_le_mul_left _ hr
    linarith [(mul_le_mul_of_nonneg_right hp dist_nonneg).trans hd]
  constructor
  · rw [← dist_eq_norm]
    have hh := dist_triangle ξ (κ • unitDir (p-q)) (κ • unitDir (x-q))
    rw [rescale_dist,abs_of_pos hκ] at hh
    linarith [mul_le_mul_of_nonneg_left hl hκ.le,mul_pos hκ ha.1]
  have hh := norm_sub_norm_le ξ (κ • unitDir (p-q))
  rwa [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos hκ] at hh

def Transmits (z : space n) (K : Body) (r a t : ℝ) (x ξ : Plane) : Prop :=
  ∃ (w : List (Fin n)) (y v : Plane), PhysicalSweep z K x (unitDir ξ) t w y v ∧
    (w.length:ℝ) ≤ 2+(8/3)*t ∧
    (∀ s ∈ Icc 0 t, ∃ (f l : List (Fin n)) (p d : Plane), w = f ++ l ∧
      PhysicalSweep z K x (unitDir ξ) s f p d ∧ ∀ j, (r/2+s)*a/16 ≤ dist p (point j z)) ∧
    (∀ p : Plane, dist y p ≤ r*a/64 → ∀ j : Fin n, p ≠ point j z ∧
      ∀ η : ℝ, 0 ≤ η → ‖ξ‖*a/32 < ‖‖ξ‖ • v + η • unitDir (p-point j z)‖)

theorem Packet.transmits (Q : Packet z i B (r/2) a x ξ) (H : NearTable z K)
    (hd : Departure z K x (unitDir ξ)) (ht : t ∈ Icc 0 B) : Transmits z K r a t x ξ := by
  obtain ⟨w,y,v,hw⟩ := Q.continue_to H hd ht
  have hl := H.count hw.sweep.run
  rw [unit_norm Q.nonzero,mul_one] at hl
  refine ⟨w,y,v,hw,hl,?_,?_⟩
  · intro s hs
    obtain ⟨f,l,p,d,hf,hp⟩ := hw.prefix hs.1 hs.2
    exact ⟨f,l,p,d,hf,hp,Q.clearance H hp.sweep (hs.2.trans ht.2)⟩
  intro p hp j
  have hη (η : ℝ) (hη : 0 ≤ η) := Q.terminal H hw.sweep ht.2
    (p:=p) (by linarith) j (norm_pos_iff.mpr Q.nonzero) hη
  exact ⟨(hη 0 le_rfl).1,fun η he => (hη η he).2⟩

def Alternative (z : space n) (K : Body) (i : Fin n) (r a t : ℝ) (u : FilterMask)
    (U : Set Plane) : Prop :=
  ∀ p ∈ U, u.f p ≠ 1 → ∀ x : Plane, dist p x ≤ r*a/512 →
    ∀ ξ : Plane, Departure z K x (unitDir ξ) → ∀ κ : ℝ, 0 < κ →
      (κ*a/128 < ‖ξ - κ • unitDir (p-point (i+1) z)‖ ∧
        ‖ξ‖ - κ ≤ ‖ξ - κ • unitDir (p-point (i+1) z)‖) ∨
      (κ/2 < ‖ξ‖ ∧ Transmits z K r a t x ξ)

theorem Screen.alternative (hw : Screen z i B a D u) (H : NearTable z K)
    (hr : 0 < r) (ha : a ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 B)
    {U : Set Plane} (hU : ∀ p ∈ U, r ≤ dist p (point (i+1) z)) :
    Alternative z K i r a t u U := by
  intro p hp hu x hx ξ hd κ hκ
  rcases lt_or_ge (κ*a/64) (dist ξ (κ • unitDir (x-point (i+1) z))) with h|h
  · exact .inl (initial_gradient hr ha (hU _ hp) hx hκ h)
  obtain ⟨hm,hq⟩ := packet hr ha (hU _ hp) (hw.away p hu)
    (x:=x) (by linarith [mul_pos hr ha.1]) hκ h
  exact .inr ⟨hm,hq.transmits H hd ht⟩

end Polygon.Transfer.Shear.Billiard.Angular
