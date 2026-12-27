import Polygon.CapacityRadial
import Polygon.CutResponse

/-! The open edge of a boundary point with positive folded distance is
specified by its unique active normal. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Metric Tangential OrbitMark Clusters Real
open scoped RealInnerProductSpace

variable {n : ℕ} {R : Body} {p : Plane} {i j : Fin n}

lemma radial_nonneg (hn : 3 ≤ n) (hR : Regular n R) (p : Boundary R) : 0 ≤ radial n p := by
  have hb := mem_closedBall.mp (in_disk hn hR (R.compact.isClosed.frontier_subset p.property))
  rw [dist_zero_right] at hb
  let k : Fin n := ⟨0,by omega⟩
  have h₁ := side_norm (unit k) (apothem n) (-edge)
  rw [left_vertex hn,vertex_norm hn,neg_sq] at h₁
  rw [radial,sub_nonneg,sqrt_le_iff]
  exact ⟨edge_pos.le,by linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]⟩

lemma split_face (hp : ⟪Contact.normal n i,p⟫ = apothem n) :
    apothem n • Contact.normal n i +
      ⟪turn (Contact.normal n i),p⟫ • turn (Contact.normal n i) = p := by
  rw [← hp]
  exact split_basis (unit _) _

lemma tangent_lt (hp : ⟪Contact.normal n i,p⟫ = apothem n) (h : 0 < radial n p) :
    |⟪turn (Contact.normal n i),p⟫| < edge := by
  have hv := radial_val i ⟪turn (Contact.normal n i),p⟫
  rw [split_face hp] at hv
  exact sub_pos.mp (hv ▸ h)

lemma face_unique (hn : 3 ≤ n) (hR : Regular n R)
    (h₁ : ⟪Contact.normal n i,p⟫ = apothem n)
    (h₂ : ⟪Contact.normal n j,p⟫ = apothem n)
    (h : 0 < radial n p) : i = j := by
  let u := Contact.normal n i
  let v := Contact.normal n j
  let z := ⟪turn u,p⟫
  have hz : |z| < edge := tangent_lt h₁ h
  have he : apothem n * ⟪v,u⟫ + z * ⟪v,turn u⟫ = apothem n := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right]
    exact (congrArg (fun y => ⟪v,y⟫) (split_face h₁)).trans h₂
  have hb (x) (hx : |x| ≤ edge) : (x-z) * ⟪v,turn u⟫ ≤ 0 := by
    have hl : ⟪v,apothem n • u + x • turn u⟫ ≤ apothem n :=
      bound_face hn hR (regular_span hn hR i x hx) j
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at hl
    linarith
  have hz' : ⟪v,turn u⟫ = 0 := by
    rw [abs_lt] at hz
    rcases lt_trichotomy ⟪v,turn u⟫ 0 with h|h|h
    · exact (not_lt.mpr (hb (-edge) (by rw [abs_neg,abs_of_pos edge_pos]))
        (mul_pos_of_neg_of_neg (sub_neg.mpr hz.1) h)).elim
    · exact h
    exact (not_lt.mpr (hb edge (abs_of_pos edge_pos).le)
      (mul_pos (sub_pos.mpr hz.2) h)).elim
  rw [hz',mul_zero,add_zero] at he
  have hdot := mul_left_cancel₀ (geom hn).2.2.2.ne' (he.trans (mul_one _).symm)
  have hnorm : ‖v - u‖^2 = 0 := by
    rw [norm_sub_sq_real,hdot,show ‖v‖ = 1 from unit j,show ‖u‖ = 1 from unit i]
    norm_num
  exact normal_inj hn (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm

end Polygon.Capacity.Side
