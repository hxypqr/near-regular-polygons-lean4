import Polygon.OrbitShearRecutLaunch

/-! Along every side or diagonal direction, a ray starting at a vertex
reaches a second vertex before any proper reflection. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real OrbitMark Transfer.Ray Axis
variable {n : ℕ} [NeZero n] {K : Body} {L : Leg n}

lemma vertex_ahead (H : Arena (0 : space n) K) (h : Trajectory K L 0)
    {r : ℝ} (hr : 0 < r) {j : Fin n}
    (hj : line (point L.start 0) (outgoing L) r = point j 0) : L.word = [] := by
  apply (Trip.realized h H).unique
  have hc : clear (0 : space n) (point L.start 0) (point j 0) := by
    obtain ⟨s,_,hs⟩ := Trip.enters h
    intro i
    by_contra! hn
    have h₀ := le_antisymm (H.bound i L.start) hn.1
    have h₁ := le_antisymm (H.bound i j) hn.2
    rw [← hj,line,map_add,map_smul,smul_eq_mul,h₀] at h₁
    have hz : face 0 i (outgoing L) = 0 :=
      (mul_eq_zero.mp (show r * face 0 i (outgoing L) = 0 by linarith)).resolve_left hr.ne'
    have hu := (H.strict _).mp hs i
    change face 0 i (line (point L.start 0) (outgoing L) s) < 1 at hu
    rw [line,map_add,map_smul,smul_eq_mul,h₀,hz,mul_zero,add_zero] at hu
    exact lt_irrefl _ hu
  have hf := H.finish (.inl ⟨H.vertex L.start,hr,fun _ => hc⟩) hj
    (H.vertex j) (H.vertex_frontier j)
  exact .stop hf (hj.symm ▸ H.vertex j)

theorem axial_direct (hn : 5 ≤ n) (hK : Regular n K) (h : Trajectory K L 0)
    {j : ℤ} (hj : bearing L = j * (π/n)) : L.word = [] := by
  have ht : 0 < π/n := by positivity
  have h₀ : 0 ≤ (j:ℝ) := nonneg_of_mul_nonneg_left (hj ▸
    (show 0 ≤ bearing L from InnerProductGeometry.angle_nonneg _ _)) ht
  have h₁ : (j:ℝ) + 2 < n := by
    apply lt_of_mul_lt_mul_right _ ht.le
    rw [add_mul,← hj,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact bearing_upper hn hK h
  have h₂ : 0 ≤ j := by exact_mod_cast h₀
  have h₃ : j + 2 < (n:ℤ) := by exact_mod_cast h₁
  let k : Fin n := ⟨j.toNat+1,by omega⟩
  have hk : 0 < k.val := Nat.succ_pos _
  have hm : (k.val:ℝ)*(π/n) - π/n = bearing L := by
    have he : (k.val:ℝ) = (j:ℝ) + 1 := by
      exact_mod_cast (show (k.val:ℤ) = j + 1 by unfold k; simp;omega)
    rw [he,hj]
    ring
  have hq : 0 < Fan.C n k.val := zero_lt_one.trans_le (Fan.C_ge hn hk k.isLt)
  have hl : 0 < L.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr L.nonzero)
  refine vertex_ahead (regular (by omega) hK) h (div_pos hq hl) (j := L.start+k) ?_
  rw [line,launch_vector hn hK h,smul_smul,div_mul_cancel₀ _ hl.ne',point_zero,point_zero,
    ← hm,← direct_vector hn,add_sub_cancel]

end Polygon.Transfer.Shear.Billiard

