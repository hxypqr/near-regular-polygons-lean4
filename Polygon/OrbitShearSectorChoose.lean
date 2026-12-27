import Polygon.OrbitShearReadComplete
import Polygon.OrbitShearSectorLaunch

/-! # A single initial room for the entire angular interval -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real OrbitMark Billiard RegularTiles Scan
variable {n : ℕ} [NeZero n] {K : Body} {L : Leg n} {j : ℤ} {s : Bool} {v : ℝ}

def Xdir (i : Fin n) (j : ℤ) (s : Bool) : Plane :=
  if s then J (turn (j*(π/n)) (side i)) else -J (turn (j*(π/n)) (side i))

lemma direction_formula (i : Fin n) (j : ℤ) (s : Bool) (t r : ℝ) :
    (r*sin t) • Xdir i j s + (r*cos t) • turn (j*(π/n)) (side i) =
      r • turn (atWall n j s t) (side i) := by
  rw [atWall,add_comm ((j:ℝ)*(π/n)),← turn_comp]
  have he (u : ℝ) (p : Plane) : turn u p = cos u • p + sin u • J p := rfl
  rw [he (oriented s t)]
  cases s <;> simp only [Xdir,oriented,if_true,Bool.false_eq_true,if_false,sin_neg,cos_neg] <;> module

lemma enter_angle (hn : 5 ≤ n) (hK : Regular n K)
    (ht : Trajectory K L 0) (hv : v ∈ Set.Ioo (0:ℝ) π) (ha : atWall n j s v = bearing L) :
    Enters L.start (Xdir L.start j s) (turn (j*(π/n)) (side L.start)) := by
  obtain ⟨k,hk,m,he⟩ := reduce_index hn j
  let e := up L.start k
  have hem : turn (j*(π/n)) (side L.start) = cos (m*π) • e := by
    rw [he,add_comm,← turn_comp]
    change turn (m*π) e = _
    rw [turn,rot_apply,sin_int_mul_pi,zero_smul,add_zero]
  have hq : bearing L - direction n k = m*π + oriented s v := by
    rw [← ha,atWall,he]
    ring
  have hs : 0 < L.length 0 * sin v :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr L.nonzero)) (sin_pos_of_pos_of_lt_pi hv.1 hv.2)
  have hsig : sin (bearing L-direction n k) = cos (m*π) * sin (oriented s v) := by
    rw [hq,sin_add,sin_int_mul_pi,zero_mul,zero_add]
  obtain ⟨hl,hr⟩ := launch_range hn hK ht hk
  have hdown (h : L.length 0 * sin (bearing L-direction n k) < 0) :
      Enters L.start (-J e) e ∧ Enters L.start (-J e) (-e) := by
    have hh := hr h
    have hd := decreasing hn L.start (by omega : k-2+2 ≤ n)
    rw [Nat.sub_add_cancel hh] at hd
    exact hd
  rw [Xdir,hem]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (abs_cos_int_mul_pi m) with h|h
  · rw [h,one_smul]
    rw [h,one_mul] at hsig
    cases s
    · simp [oriented] at hsig ⊢
      exact (hdown (by rw [hsig,mul_neg];linarith)).1
    · simp [oriented] at hsig ⊢
      exact (increasing hn L.start (hl (by rwa [hsig]))).1
  · rw [h,neg_one_smul]
    rw [h,neg_one_mul] at hsig
    cases s
    · simp [oriented] at hsig ⊢
      exact (increasing hn L.start (hl (by rwa [hsig]))).2
    · simp [oriented] at hsig ⊢
      exact (hdown (by rw [hsig,mul_neg];linarith)).2

/-- The input trajectory fixes the chamber and the orientation, not just
its slope at a single point of the interval. -/
theorem choose (hn : 5 ≤ n) (hK : Regular n K)
    (ht : Trajectory K L 0) (hv : v ∈ Set.Ioo (0:ℝ) π) (ha : atWall n j s v = bearing L) :
    ∃ (P : Itinerary n) (F : Room), Has n P.first.j P.first.left F ∧
      F.locate 0 P.first.u = point L.start 0 ∧
      (∀ t r, F.speed (r*sin t) (r*cos t) = r • turn (atWall n j s t) (side L.start)) ∧
      P.casts (L.length 0*sin v) (L.length 0*cos v) := by
  obtain ⟨k,a,F,u,hF,hu,hp,hx,hy⟩ := enter_angle hn hK ht hv ha
  have he (t r : ℝ) : F.speed (r*sin t) (r*cos t) = r • turn (atWall n j s t) (side L.start) := by
    rw [Room.speed,hx,hy,direction_formula]
  have hs : 0 < L.length 0*sin v := mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr L.nonzero))
    (sin_pos_of_pos_of_lt_pi hv.1 hv.2)
  have htr : Trip 0 K (point L.finish 0) (F.locate 0 u)
      (F.speed (L.length 0*sin v) (L.length 0*cos v)) 1 L.word := by
    rw [he,ha,← launch_vector hn hK ht,hp]
    exact ht
  obtain ⟨P,hk,ha,hu,hP⟩ := itinerary hn hK hs hF hu htr
  exact ⟨P,F,by rwa [hk,ha],by rwa [hu],he,hP⟩

end Polygon.Transfer.Shear.Axis.Strips.Sector

