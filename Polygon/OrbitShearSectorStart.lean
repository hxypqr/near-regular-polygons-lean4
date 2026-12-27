import Polygon.OrbitShearSectorPolar
import Polygon.OrbitShearSectorSeam

/-! # Initial data for the shear on a fixed lift of a half-circle -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real OrbitMark Billiard RegularTiles
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {v r b : ℝ} {j : ℤ} {s : Bool}

def Start (n : ℕ) [NeZero n] (j : ℤ) (s : Bool) (v r : ℝ) : Prop :=
  ∃ (P : Itinerary n) (F : Room) (i : Fin n) (f : ℝ → ℝ),
    Has n P.first.j P.first.left F ∧ F.locate 0 P.first.u = point i 0 ∧
    P.casts (r*sin v) (r*cos v) ∧
    (∀ t l, F.speed (l*sin t) (l*cos t) = l • turn (f t) (side i)) ∧
    f v ∈ Set.Icc (0:ℝ) (wedge n) ∧
    (∀ w ∈ Set.Ioo (0:ℝ) π, |f w-f v| < π) ∧
    ∀ w, SameProng (wedge n) (atWall n j s w) (f w)

omit [NeZero n] in
lemma seam_lift (hn : 5 ≤ n) (h : SameProng (wedge n) (atWall n j s v) b)
    (hb : b = 0 ∨ b = wedge n) (w : ℝ) :
    SameProng (wedge n) (atWall n j s w) (b + (w-v)) := by
  obtain ⟨k,a,hk,ha⟩ := align hn h
  apply Eq.trans (ha w)
  rw [atWall] at hk ⊢
  cases a with
  | true =>
    simp only [oriented,if_true] at hk ⊢
    rw [show k*(π/n)+w = b+(w-v) by linarith]
  | false =>
    simp only [oriented,Bool.false_eq_true,if_false] at hk ⊢
    rcases hb with rfl|rfl
    · rw [show k*(π/n)+ -w = -(0+(w-v)) by linarith]
      exact Eq.symm (SameProng.neg rfl)
    · rw [show k*(π/n)+ -w = 2*wedge n-(wedge n+(w-v)) by linarith]
      exact Eq.symm (SameProng.back (wedge_pos hn) rfl)

lemma start_seam (hn : 5 ≤ n) (hv : v ∈ Set.Ioo (0:ℝ) π)
    (h : SameProng (wedge n) (atWall n j s v) b) (hb : b = 0 ∨ b = wedge n) :
    Start n j s v 1 := by
  obtain ⟨i,a,ha,_⟩ := align hn h
  obtain ⟨k,hk,hv'⟩ := integral_seam hn hv (j := i) (s := a) (by rwa [ha])
  let f := fun t : ℝ => b + (t-v)
  have hf : f v ∈ Set.Icc (0:ℝ) (wedge n) := by
    simp only [f,sub_self,add_zero]
    rcases hb with rfl|rfl
    · exact ⟨le_rfl,(wedge_pos hn).le⟩
    · exact ⟨(wedge_pos hn).le,le_rfl⟩
  have hs (w : ℝ) (hw : w ∈ Set.Ioo (0:ℝ) π) : |f w-f v| < π := by
    simp only [f,sub_self,add_zero,add_sub_cancel_left]
    exact abs_lt.mpr ⟨by linarith [hv.2,hw.1],by linarith [hv.1,hw.2]⟩
  have hL : ∀ w, SameProng (wedge n) (atWall n j s w) (f w) := seam_lift hn h hb
  let p : Fin n := 0
  rcases hb with rfl|rfl
  · obtain ⟨P,hj,hl,hu,hP⟩ := seam_cell hn hk (.inl rfl)
    refine ⟨P,base p k,p+(k:Fin n),f,by rw [hj,hl];exact base_has _ hk,?_,?_,?_,hf,hs,hL⟩
    · rw [hu,one_mul,point_zero,(base_left hn p k).2]
    · rw [one_mul,one_mul,hv']
      rwa [one_mul] at hP
    · intro t l
      simp only [f,zero_add,hv',seam_upper hn]
  · let m := n-2-k
    have hm : m+2 ≤ n := by unfold m;omega
    have hm' : (m:ℝ) + k + 2 = n := by
      exact_mod_cast (show m+k+2=n by unfold m;omega)
    have he : ((m:ℝ)+1)*(π/n) = π-v := by
      have he := congrArg (fun q : ℝ => q*(π/n)) hm'
      have hπ : (n:ℝ)*(π/n)=π := mul_div_cancel₀ _ (by positivity)
      linarith
    obtain ⟨P,hj,hl,hu,hP⟩ := seam_cell hn hm (.inr rfl)
    refine ⟨P,base p m,p,f,by rw [hj,hl];exact base_has _ hm,?_,?_,?_,hf,hs,hL⟩
    · rw [hu,neg_one_mul,point_zero,(base_left hn p m).1]
    · rw [one_mul,one_mul]
      rwa [width,he,sin_pi_sub,cos_pi_sub,neg_one_mul,neg_neg] at hP
    · intro t l
      rw [seam_speed,show f t = ((m:ℝ)-1)*(π/n)+t by
        unfold f wedge
        rw [mul_div_assoc]
        linarith]

end Polygon.Transfer.Shear.Axis.Strips.Sector

