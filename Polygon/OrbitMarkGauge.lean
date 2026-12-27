import Polygon.OrbitMarkRotation

/-! # Choosing a centred representative with zero rotation coordinate

Subtract the centroid and rotate by the normalized pair (a,−b), where
a and b are the inner products of the list with the regular list and its
quarter-turn. At the regular list a is positive and b vanishes.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
open Real Filter Topology Finset

variable {n : ℕ}

def mean (w : Fin n → Plane) := (n:ℝ)⁻¹ • ∑ i, w i
def centered (w : Fin n → Plane) (i : Fin n) := w i - mean w

theorem centered_sum (hn : 3 ≤ n) (w : Fin n → Plane) : ∑ i, centered w i = 0 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [centered,mean,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hn',sub_self]

theorem centered_ref (hn : 3 ≤ n) : centered (vertex n) = vertex n := by
  funext i
  simp only [centered,mean,vertex_sum hn,smul_zero,sub_zero]

def radial (w : Fin n → Plane) := ∑ i, inner ℝ (vertex n i) (centered w i)
def angular (w : Fin n → Plane) := ∑ i, inner ℝ (J (vertex n i)) (centered w i)
def scale (w : Fin n → Plane) := √(radial w ^ 2 + angular w ^ 2)

theorem radial_pos (hn : 3 ≤ n) : 0 < radial (vertex n) := by
  simp only [radial,centered_ref hn,real_inner_self_eq_norm_sq,vertex_norm hn,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  have := radius_pos hn
  positivity

theorem angular_zero (hn : 3 ≤ n) : angular (vertex n) = 0 := by
  simp only [angular,centered_ref hn,J_inner_self,sum_const_zero]

theorem scale_ref (hn : 3 ≤ n) : scale (vertex n) = radial (vertex n) := by
  rw [scale,angular_zero hn,zero_pow (by decide : 2 ≠ 0),add_zero,sqrt_sq (radial_pos hn).le]

def co (w : Fin n → Plane) :=
  if scale w = 0 then 1 else radial w / scale w

def si (w : Fin n → Plane) := -(angular w / scale w)

theorem scale_sq (w : Fin n → Plane) :
    scale w ^ 2 = radial w ^ 2 + angular w ^ 2 := sq_sqrt (by positivity)

theorem unit (w : Fin n → Plane) : co w ^ 2 + si w ^ 2 = 1 := by
  by_cases h : scale w = 0
  · simp [co,si,h]
  rw [co,if_neg h,si,neg_sq,div_pow,div_pow,← add_div,← scale_sq,div_self (by positivity)]

theorem cancel (w : Fin n → Plane) : co w * angular w + si w * radial w = 0 := by
  by_cases h : scale w = 0
  · have ht := scale_sq w
    rw [h] at ht
    have hz : angular w = 0 := by nlinarith [sq_nonneg (radial w)]
    simp [si,hz]
  rw [co,if_neg h,si]
  ring

def gauge (w : Fin n → Plane) : Plane ≃ᵢ Plane :=
  (IsometryEquiv.addRight (-mean w)).trans (rotation (co w) (si w) (unit w)).toIsometryEquiv

theorem gauge_apply (w : Fin n → Plane) (i : Fin n) :
    gauge w (w i) = rot (co w) (si w) (centered w i) := by
  rw [centered,sub_eq_add_neg]
  rfl

def diff (w : Fin n → Plane) (i : Fin n) := gauge w (w i) - vertex n i

theorem diff_sum (hn : 3 ≤ n) (w : Fin n → Plane) : ∑ i, diff w i = 0 := by
  simp only [diff,gauge_apply,sum_sub_distrib,← map_sum,centered_sum hn,map_zero,
    vertex_sum hn,sub_zero]

theorem diff_angular (w : Fin n → Plane) :
    ∑ i, inner ℝ (J (vertex n i)) (diff w i) = 0 := by
  simp only [diff,gauge_apply,rot_apply,inner_sub_right,J_inner_self,sub_zero,inner_add_right,
    inner_smul_right,J_inner,sum_add_distrib,← mul_sum]
  exact cancel w

theorem diff_ref (hn : 3 ≤ n) : diff (vertex n) = 0 := by
  have hp := (radial_pos hn).ne'
  funext i
  simp [diff,gauge_apply,rot_apply,centered_ref hn,co,si,scale_ref hn,hp,angular_zero hn]

theorem diff_continuous (hn : 3 ≤ n) :
    ContinuousAt (diff (n := n)) (vertex n) := by
  have hw : Continuous (centered (n := n)) := by unfold centered mean; fun_prop
  have hr : Continuous (radial (n := n)) := by unfold radial; fun_prop
  have ht : Continuous (angular (n := n)) := by unfold angular; fun_prop
  have hs : Continuous (scale (n := n)) := by unfold scale; fun_prop
  have hp : scale (vertex n) ≠ 0 := (scale_ref hn).trans_ne (radial_pos hn).ne'
  have hc : ContinuousAt (co (n := n)) (vertex n) := by
    have he : co =ᶠ[𝓝 (vertex n)] (fun w => radial w / scale w) := by
      filter_upwards [(hs.tendsto _).eventually_ne hp] with w h
      exact if_neg h
    exact (hr.continuousAt.div hs.continuousAt hp).congr he.symm
  have hi : ContinuousAt (si (n := n)) (vertex n) :=
    (ht.continuousAt.div hs.continuousAt hp).neg
  have hj : Continuous J := J.continuous_of_finiteDimensional
  apply continuousAt_pi.mpr
  intro i
  simp only [diff,gauge_apply,rot_apply]
  fun_prop

theorem diff_limit (hn : 3 ≤ n) {R : Body} (hR : Regular n R)
    {K : ℕ → Body} (hK : ∀ j, NGon n (K j)) (ht : Approaches K R) :
    Tendsto (fun j => diff (vertices n (K j) R)) atTop (𝓝 0) := by
  simpa only [diff_ref hn,Function.comp_def] using (diff_continuous hn).tendsto.comp
    (vertices_limit hn hR hK ht)

end OrbitMark
end Polygon
