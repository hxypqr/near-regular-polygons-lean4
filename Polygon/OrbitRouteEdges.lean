import Polygon.OrbitCylinderShort

/-! # Uniform separation of edges and control of the corner angles

In a fixed marked neighborhood of the regular polygon with at least
five sides, all interior angles are obtuse and all non-neighboring edges
stay at least three quarters of a side apart. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real Filter Topology OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {x : space n} {K : Body} {i j : Fin n} {p q : Plane}

structure NearTable (x : space n) (K : Body) : Prop extends Arena x K where
  high : 5 ≤ n
  close : ∀ i, dist (point i x) (point i 0) ≤ 1/8
  obtuse : ∀ i, 0 < inner ℝ (movedSide i x) (movedSide (i+1) x)

lemma near_tables (hn : 5 ≤ n) (hK : Regular n K) :
    ∀ᶠ x in 𝓝 (0 : space n), NearTable x (OrbitFactor.body (by omega) hK x) := by
  have hp (i : Fin n) : ∀ᶠ x in 𝓝 (0 : space n), dist (point i x) (point i 0) ≤ 1/8 := by
    have h : Continuous (fun x : space n => dist (point i x) (point i 0)) := by
      unfold point
      fun_prop
    exact (h.continuousAt.eventually (gt_mem_nhds
      (show dist (point i 0) (point i 0) < 1/8 by simp))).mono fun _ h => h.le
  have ht (i : Fin n) : ∀ᶠ x in 𝓝 (0 : space n),
      0 < inner ℝ (movedSide i x) (movedSide (i+1) x) := by
    have hh : Continuous (fun x : space n => inner ℝ (movedSide i x) (movedSide (i+1) x)) := by
      simp_rw [movedSide_eq]
      fun_prop
    apply hh.continuousAt.eventually
    apply lt_mem_nhds
    simp only [movedSide_eq,map_zero,add_zero]
    rw [Shear.side_next hn,turn,rot_apply,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,side_unit (by omega),
      real_inner_comm (J (side i)) (side i),J_inner_self]
    simp only [one_pow,mul_one,mul_zero,add_zero]
    have h₄ : (4:ℝ) < n := by exact_mod_cast (show 4 < n by omega)
    apply cos_pos_of_mem_Ioo
    rw [Twist.angle,← mul_div_assoc]
    exact ⟨by linarith [pi_pos,show 0 < 2*π/(n:ℝ) by positivity],
      (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by nlinarith [pi_pos])⟩
  filter_upwards [nearby (by omega) hK,eventually_all.mpr hp,eventually_all.mpr ht]
    with x ha hb hc using ⟨ha,hn,hb,hc⟩

def Apart (i j : Fin n) := j ≠ i ∧ j ≠ i+1 ∧ j+1 ≠ i

lemma apart_unit (hn : 5 ≤ n) (h : Apart i j) (hp : p ∈ edge 0 i) (hq : q ∈ edge 0 j) :
    1 ≤ dist p q := by
  let k := j-i
  have hk : i+k = j := by unfold k;abel
  have hd : 2 ≤ k.val := by
    by_contra! hd
    by_cases hz : k.val = 0
    · have he : k = 0 := Fin.ext hz
      rw [he,add_zero] at hk
      exact h.1 hk.symm
    have he : k = 1 := by
      apply Fin.ext
      rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
      omega
    exact h.2.1 (by rw [← hk,he])
  have ht : k.val+2 ≤ n := by
    by_contra! ht
    have hz : k+1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),
        show k.val+1=n by omega,Nat.mod_self,Fin.val_zero]
    exact h.2.2 (by rw [← hk,add_assoc,hz,add_zero])
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  obtain ⟨c,d,hc,hd',hcd,rfl⟩ := hq
  have he := Chord.separated (by omega : 3 ≤ n) i hd ht (u:=b) (v:=d)
    ⟨hb.le,by linarith⟩ ⟨hd'.le,by linarith⟩
  rw [hk,Chord.onEdge,Chord.onEdge,Chord.along,Chord.along,show 1-b = a by linarith,
    show 1-d = c by linarith] at he
  simp only [point_zero]
  exact le_of_sq_le_sq (by rw [one_pow];exact he) dist_nonneg

namespace NearTable
variable (H : NearTable x K)
include H

lemma shadow (hp : p ∈ edge x i) : ∃ u ∈ edge 0 i, dist p u ≤ 1/8 := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  refine ⟨a • point i 0 + b • point (i+1) 0,⟨a,b,ha,hb,hab,rfl⟩,?_⟩
  have h₁ := H.close i
  have h₂ := H.close (i+1)
  rw [dist_eq_norm] at h₁ h₂ ⊢
  rw [add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le]
  linarith [mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₂ hb.le]

lemma gap (h : Apart i j) (hp : p ∈ edge x i) (hq : q ∈ edge x j) :
    3/4 ≤ dist p q := by
  obtain ⟨u,hu,hu'⟩ := H.shadow hp
  obtain ⟨v,hv,hv'⟩ := H.shadow hq
  linarith [apart_unit H.high h hu hv,dist_triangle u p q,dist_triangle u q v,dist_comm p u]

lemma vertex_gap (hp : p ∈ edge x i) (h₁ : j ≠ i) (h₂ : j ≠ i+1) :
    3/4 ≤ dist (point j x) p := by
  obtain ⟨u,hu,hu'⟩ := H.shadow hp
  linarith [unit_gap H.high h₁ h₂ hu,H.close j,
    dist_triangle (point j 0) (point j x) p,dist_triangle (point j 0) p u,
    dist_comm (point j x) (point j 0)]

end NearTable
end Polygon.Transfer.Shear.Billiard
