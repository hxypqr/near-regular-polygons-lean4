import Polygon.OrbitRouteBearings

/-! # Coherent packet centers, momenta and two physical polar charts -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Real Set OrbitMark InnerProductGeometry Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i : Fin n}
    {u v x y ξ : Plane} {a B r t κ : ℝ} {w : List (Fin n)}

structure Packet (z : space n) (i : Fin n) (B r a : ℝ) (x ξ : Plane) : Prop where
  radius : 0 < r
  width : a ∈ Ioc (0:ℝ) 1
  annulus : r ≤ dist x (point (i+1) z)
  outside : Outside z i B (a/2) x
  nonzero : ξ ≠ 0
  aligned : angle (unitDir (x - point (i+1) z)) (unitDir ξ) ≤ a/16

lemma packet (hr : 0 < r) (ha : a ∈ Ioc (0:ℝ) 1) (hu : r ≤ dist u (point (i+1) z))
    (hm : Outside z i B a u) (hx : dist u x ≤ r*a/8) (hκ : 0 < κ)
    (hξ : dist ξ (κ • unitDir (x-point (i+1) z)) ≤ κ*a/64) :
    κ/2 < ‖ξ‖ ∧ Packet z i B (r/2) a x ξ := by
  obtain ⟨hd,ho⟩ := hm.move hr hu ha.2 hx
  let b := unitDir (x-point (i+1) z)
  have hb : ‖b‖ = 1 :=
    unit_norm (sub_ne_zero.mpr (dist_pos.mp ((half_pos hr).trans_le hd)))
  change dist ξ (κ • b) ≤ _ at hξ
  rw [dist_comm] at hξ
  have he := norm_sub_norm_le (κ • b) ξ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hκ,hb,mul_one,←dist_eq_norm] at he
  have hv : κ/2 < ‖ξ‖ := by linarith [mul_le_mul_of_nonneg_left ha.2 hκ.le]
  have hn := norm_pos_iff.mp ((half_pos hκ).trans hv)
  refine ⟨hv,half_pos hr,ha,hd,ho,hn,?_⟩
  have hs := radial_error hκ hb hn
  apply le_of_mul_le_mul_left _ hκ
  change κ * angle b (unitDir ξ) ≤ _
  linarith [mul_le_mul_of_nonneg_left (angular_lower hb (unit_norm hn)) hκ.le]

lemma linear_transport (e : Plane ≃ᵢ Plane) (u v : Plane) :
    e.toRealLinearIsometryEquiv (u-v) = e u - e v := by
  rw [map_sub,IsometryEquiv.toRealLinearIsometryEquiv_apply,
    IsometryEquiv.toRealLinearIsometryEquiv_apply]
  abel

lemma radial_transport (e : Plane ≃ᵢ Plane) (u v : Plane) :
    e.toRealLinearIsometryEquiv (unitDir (u-v)) = unitDir (e u - e v) := by
  rw [unitDir,unitDir,map_smul,linear_transport,←dist_eq_norm,←dist_eq_norm,
    IsometryEquiv.dist_eq]

lemma velocity_transport (h : Sweep z K x u t w y v) :
    (Path.iso z w).toRealLinearIsometryEquiv v = u := by
  have he := linear_transport (Path.iso z w) (line y v 1) y
  rw [h.unfold_line,h.unfold_point,line,one_smul,add_sub_cancel_left] at he
  rw [he,line,line]
  module

lemma pair_transport (h : Sweep z K x u t w y v) (p q : Plane) (κ η : ℝ) :
    ‖κ • v + η • unitDir (p-q)‖ =
      ‖κ • u + η • unitDir (Path.iso z w p - Path.iso z w q)‖ := by
  rw [← (Path.iso z w).toRealLinearIsometryEquiv.norm_map (κ • v + η • unitDir (p-q)),
    map_add,map_smul,map_smul,velocity_transport h,radial_transport]

namespace Packet
variable (Q : Packet z i B r a x ξ) (H : NearTable z K)
    (hw : Sweep z K x (unitDir ξ) t w y v) (ht : t ≤ B)
include Q H hw ht

theorem avoids (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∃ (f l : List (Fin n)) (p q : Plane), w = f ++ l ∧
      Sweep z K x (unitDir ξ) s f p q ∧ ∀ j, (r+s)*a/16 ≤ dist p (point j z) := by
  have hx := dist_pos.mp (Q.radius.trans_le Q.annulus)
  let d := unitDir (x-point (i+1) z)
  let ρ := dist x (point (i+1) z)
  have he : point (i+1) z + ρ • d = x := by
    unfold ρ d
    rw [dist_eq_norm,radial]
    abel
  have hw' : Sweep z K (point (i+1) z + ρ • d) (unitDir ξ) t w y v := he.symm ▸ hw
  obtain ⟨f,l,p,q,hf,hp,hq⟩ := hw'.prefix_away H Q.radius Q.annulus Q.width.1 Q.width.2
    (unit_norm (sub_ne_zero.mpr hx)) (unit_norm Q.nonzero)
    (Q.outside.separated Q.radius hx) Q.aligned ht hs hst
  rw [he] at hp
  exact ⟨f,l,p,q,hf,hp,fun j => le_trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_left Q.annulus _)
      Q.width.1.le) (by norm_num)) (hq j)⟩

theorem terminal {p : Plane} (hp : dist y p ≤ r*a/32) (j : Fin n) {η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) :
    p ≠ point j z ∧ κ*a/32 < ‖κ • v + η • unitDir (p-point j z)‖ := by
  have hx := dist_pos.mp (Q.radius.trans_le Q.annulus)
  let d := unitDir (x-point (i+1) z)
  let ρ := dist x (point (i+1) z)
  have he : point (i+1) z + ρ • d = x := by
    unfold ρ d
    rw [dist_eq_norm,radial]
    abel
  have hw' : Sweep z K (point (i+1) z + ρ • d) (unitDir ξ) t w y v := he.symm ▸ hw
  obtain ⟨hne,hl⟩ := hw'.terminal_chart H Q.radius Q.annulus Q.width.1 Q.width.2
    (unit_norm (sub_ne_zero.mpr hx)) (unit_norm Q.nonzero)
    (Q.outside.separated Q.radius hx) Q.aligned ht (z:=w) (by omega) j hp κ η hκ hη
  rw [pair_transport hw]
  exact ⟨fun hh => hne (congrArg _ hh),hl⟩

end Packet
end Polygon.Transfer.Shear.Billiard.Angular
