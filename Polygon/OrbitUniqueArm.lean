import Polygon.OrbitUniqueSpan

/-! # A physical arm as a parametrized curve determines the reflected word -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Shear Shear.Billiard Ray
open scoped Classical Fin.CommRing
set_option maxHeartbeats 650000
variable {n m : ℕ} [NeZero n] [NeZero m] {R : Body} {L σ τ : ℝ}
    {D E : Circuit n m} {f g : ℝ → Plane} {A B : Leg n}

namespace FamilyCurve

private lemma straight_start {p v q : Plane} {w : List (Fin n)} {s : ℝ}
    (hf : Recorded R q w p v s f) :
    ∃ t : ℝ, 0 < t ∧ ∀ u ≤ t, f u = line p v u := by
  cases w with
  | nil => exact ⟨s,hf.1.pos,fun u _ => congrFun hf.2.2 u⟩
  | cons j w =>
    obtain ⟨a,g,ha,_,_,rfl⟩ := hf
    exact ⟨a,ha.pos,fun u h => if_pos h⟩

lemma Along.determines (hf : Along R A f) (hg : Along R B g)
    (hn : 3 ≤ n) (hR : Regular n R)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ A.length 0 → t ≤ B.length 0 → f t = g t) :
    A = B := by
  have ha := hf.arm hn hR
  have hb := hg.arm hn hR
  have hl : A.length 0 = B.length 0 := by
    rcases lt_trichotomy (A.length 0) (B.length 0) with hlt|he|hgt
    · have hh := h _ ha.pos.le le_rfl hlt.le
      exact (hb.noTip _ ⟨ha.pos,hlt⟩ _ (hh.symm.trans ha.finish)).elim
    · exact he
    have hh := h _ hb.pos.le hgt.le le_rfl
    exact (ha.noTip _ ⟨hb.pos,hgt⟩ _ (hh.trans hb.finish)).elim
  have hs : A.start = B.start := by
    refine CornerPlan.short_tip_injective hn ?_
    rw [← ha.start,← hb.start,h _ le_rfl ha.pos.le hb.pos.le,dist_self]
    exact zero_lt_one
  have he : A.finish = B.finish := by
    refine CornerPlan.short_tip_injective hn ?_
    rw [← ha.finish,← hb.finish,h _ ha.pos.le le_rfl hl.le,hl,dist_self]
    exact zero_lt_one
  have hv : velocity A 0 = velocity B 0 := by
    obtain ⟨u,hu,rfl⟩ := hf
    obtain ⟨v,hv,rfl⟩ := hg
    obtain ⟨a,ha₀,hu'⟩ := straight_start hu
    obtain ⟨b,hb₀,hv'⟩ := straight_start hv
    let s := min 1 (min a b)
    have hs₀ : 0 < s := lt_min one_pos (lt_min ha₀ hb₀)
    have hc : s * A.length 0 ≤ A.length 0 := mul_le_of_le_one_left ha.pos.le (min_le_left _ _)
    have hh := h _ (mul_nonneg hs₀.le ha.pos.le) hc (hc.trans hl.le)
    change u (s * A.length 0 / A.length 0) = v (s * A.length 0 / B.length 0) at hh
    rw [←hl,mul_div_cancel_right₀ _ ha.pos.ne',hu' _ ((min_le_right _ _).trans (min_le_left _ _)),
      hv' _ ((min_le_right _ _).trans (min_le_right _ _)),line,line,hs,add_right_inj] at hh
    change s • velocity A 0 = s • velocity B 0 at hh
    have hu₀ := congrArg (fun x : Plane => s⁻¹ • x) hh
    simpa only [inv_smul_smul₀ hs₀.ne'] using hu₀
  have hw : A.word = B.word := by
    have h₁ := (hf.trajectory hn hR).realized (regular hn hR)
    have h₂ := (hg.trajectory hn hR).realized (regular hn hR)
    rw [hs,hv] at h₁
    exact h₁.unique h₂
  cases A
  cases B
  simp only [Leg.mk.injEq] at *
  exact ⟨hs,he,hw⟩

end FamilyCurve
end Polygon.Transfer.NormalForm.Sectors
