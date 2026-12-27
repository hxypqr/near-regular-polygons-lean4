import Polygon.OrbitShearSectorLift

/-! # Parallel rays after a shear and signs on the whole lifted interval -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real
variable {n : ℕ} {K : Body} {x : ℝ}

lemma polar (hx : 0 < x) (y : ℝ) :
    ∃ (w l : ℝ), w ∈ Set.Ioo (0:ℝ) π ∧ 0 < l ∧ l*sin w = x ∧ l*cos w = y := by
  let l := √(x^2+y^2)
  have hl : 0 < l := by unfold l;positivity
  have hsq : l^2 = x^2+y^2 := sq_sqrt (by positivity)
  have ha : -1 < y/l := (lt_div_iff₀ hl).mpr (by nlinarith [sq_pos_of_pos hx])
  have hb : y/l < 1 := (div_lt_iff₀ hl).mpr (by nlinarith [sq_pos_of_pos hx])
  let w := arccos (y/l)
  have hw : w ∈ Set.Ioo (0:ℝ) π :=
    ⟨arccos_pos.mpr hb,arccos_lt_pi.mpr ha⟩
  have he : l * cos w = y := by unfold w;rw [cos_arccos ha.le hb.le,mul_div_cancel₀ _ hl.ne']
  refine ⟨w,l,hw,hl,?_,he⟩
  apply (sq_eq_sq₀ (mul_pos hl (sin_pos_of_pos_of_lt_pi hw.1 hw.2)).le hx.le).mp
  rw [mul_pow]
  have h₀ := congrArg (·^2) he
  rw [mul_pow] at h₀
  linear_combination l^2 * sin_sq_add_cos_sq w - h₀ + hsq

def InteriorCut (n : ℕ) [NeZero n] (K : Body) : Prop :=
  ∀ (j : ℤ) (s : Bool) (v r : ℝ), v ∈ Set.Ioo (0:ℝ) π →
    Projected n K (atWall n j s v) r →
    ∃ w l, w ∈ Set.Ioo (0:ℝ) π ∧ l*sin w = r*sin v ∧
      l*cos w = r*cos v + Twist.c n*(r*sin v) ∧ Projected n K (atWall n j s w) l

lemma full_interval [NeZero n] (hn : 5 ≤ n) (h : InteriorCut n K) : CutTable n K := by
  intro j s k v r hv hp
  obtain ⟨i,he⟩ := shift hn j k s
  let t := v-k*π
  have ht : v = k*π+t := by unfold t;ring
  have ht' : t ∈ Set.Icc (0:ℝ) π := ⟨sub_nonneg.mpr hv.1,by unfold t;linarith [hv.2]⟩
  have hx (w l : ℝ) : dx (k*π+w) l = -cos (k*π)*(l*sin w) := by
    rw [dx,sin_add,sin_int_mul_pi]
    ring
  have hy (w l : ℝ) : dy (k*π+w) l = cos (k*π)*(l*cos w) := by
    rw [dy,cos_add,sin_int_mul_pi]
    ring
  by_cases hz : t = 0 ∨ t = π
  · have hs : dx v r = 0 := by rw [ht,hx];rcases hz with hz|hz <;> simp [hz]
    exact ⟨v,r,hv,rfl,by rw [hs,mul_zero,sub_zero],hp⟩
  have h₀ : t ∈ Set.Ioo (0:ℝ) π := ⟨ht'.1.lt_of_ne (Ne.symm (not_or.mp hz).1),
    ht'.2.lt_of_ne (not_or.mp hz).2⟩
  rw [ht,he] at hp
  obtain ⟨w,l,hw,h₁,h₂,h₃⟩ := h i s t r h₀ hp
  refine ⟨k*π+w,l,⟨by linarith [hw.1],by linarith [hw.2]⟩,?_,?_,by rwa [he]⟩
  · rw [ht,hx,hx,h₁]
  · rw [ht,hy,hy,hx,h₂]
    ring

end Polygon.Transfer.Shear.Axis.Strips.Sector

