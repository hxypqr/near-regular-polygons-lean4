import Polygon.OrbitUniqueSpan
import Polygon.HeatSpectrumSupport

/-! # Converting between periodic time and the measured interval -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Coherent.Moving
open Mesh CornerPlan Stage Unfold CutOrder CornerCutoff
open scoped Classical ContDiff Fin.CommRing
set_option maxHeartbeats 760000
variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {E : Finset (Fin (P.n+1))}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {e : Fin (S.degree+1) → Fin n} {l : Fin (S.degree+1) → Beam.Image}
    {ℓ η : ℝ} {ρ : Accuracy P} {A : Stage.Spot Y Z ℓ η ρ S w}
    {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}

namespace Hit

variable [Fact (0 < L)] {t s a : ℝ}

lemma repr_time (x : AddCircle L) : ∃ t ∈ Icc 0 L, (t:AddCircle L) = x := by
  let p := AddCircle.equivIoc L 0
  refine ⟨(p x).val,?_,p.symm_apply_apply x⟩
  exact ⟨(p x).property.1.le,by simpa using (p x).property.2⟩

omit [Fact (0 < L)] in
lemma wrap_of_eq (ht : t ∈ Icc 0 L) (hs : s ∈ Icc 0 L)
    (ha : |a| < L) (he : (s:AddCircle L) = ↑t + ↑a) : Wrap L t s a := by
  have hc : (↑(s-t-a) : AddCircle L) = 0 := by simp only [AddCircle.coe_sub,he]; abel
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff L).mp hc
  rw [zsmul_eq_mul] at hj
  have hL : 0 < L := (abs_nonneg a).trans_lt ha
  rw [abs_lt] at ha
  have h : -2 < (j:ℝ) ∧ (j:ℝ) < 2 :=
    ⟨lt_of_mul_lt_mul_right (by linarith [ht.1,hs.1,hs.2,ht.2] : -2 * L < j * L) hL.le,
     lt_of_mul_lt_mul_right (by linarith [ht.1,hs.1,hs.2,ht.2] : (j:ℝ) * L < 2 * L) hL.le⟩
  have hh : -2 < j ∧ j < 2 := by exact_mod_cast h
  have hq : j = 0 ∨ j = 1 ∨ j = -1 := by omega
  rcases hq with rfl|rfl|rfl <;> norm_num at hj
  · left; linarith
  · right; left; linarith
  · right; right; linarith

abbrev curve (L : ℝ) [Fact (0 < L)] (f : ℝ → Plane) := AddCircle.liftIoc L 0 f

variable {σ : ℝ} {D : Circuit n r} {f : ℝ → Plane}
lemma sample_circle (hf : FamilyCurve.Follows σ R D L f)
    (P : Subdivision hn hR L) (ht : t ∈ Icc 0 L) (j : Fin (P.n+1)) :
    FamilyCurve.sample P f t j = curve L f ((t : AddCircle L) + ↑((j.val:ℝ)*P.t)) := by
  have hh := FamilyCurve.sample_time P ht j
  unfold FamilyCurve.sample curve
  rw [←AddCircle.coe_add,HexCurve.glue]
  split
  next h => exact (hf.lift_at ⟨hh.1,h⟩).symm
  next h =>
    have ht' : t + (j.val:ℝ)*P.t - L ∈ Icc 0 L :=
      ⟨by linarith,by linarith [P.pos,hh.2]⟩
    have h₀ := hf.lift_at ht'
    rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero] at h₀
    exact h₀.symm

end Hit
end Polygon.Transfer.NormalForm.Sectors
