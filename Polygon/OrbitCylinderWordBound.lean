import Polygon.OrbitCylinderCandidates

/-! # Bounding the number of physical words at an isolated length -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Axis Billiard
variable {n m : ℕ} [NeZero n] {K : Body}

/-- In the open vertex sector, the two choices in cell j are measured
from its right and left endpoint respectively. -/
def cellAngle (t : ℝ) (j : Fin (n-2)) (s : Bool) : ℝ :=
  if s then (j.val+1 : ℝ) * (π/n) + t else j.val * (π/n) - t

lemma cell_of_bearing (hn : 5 ≤ n) (hK : Regular n K)
    {M : Leg n} (hm : Trajectory K M 0) {t : ℝ} (ht : t ∈ Set.Ioo (-(π/n)) 0)
    (hh : ∃ k : Fin (n+1), bearing M = k.val * (π/n) + t ∨
      bearing M = k.val * (π/n) - t) :
    ∃ j : Fin (n-2), ∃ s, bearing M = cellAngle (n := n) t j s := by
  obtain ⟨k,hk⟩ := hh
  have htop := bearing_upper hn hK hm
  have hlow : 0 ≤ bearing M := InnerProductGeometry.angle_nonneg ..
  have hpos : 0 < π/n := by positivity
  have hπ : (n:ℝ)*(π/n) = π := by field_simp
  rcases hk with h|h
  · have hk₀ : 1 ≤ k.val := by
      by_contra! h'
      rw [show k.val = 0 by omega,Nat.cast_zero,zero_mul] at h
      linarith [ht.2]
    have hk₁ : k.val + 2 ≤ n := by
      by_contra! h'
      have he := mul_le_mul_of_nonneg_right
        (show (n:ℝ) ≤ k.val + 1 by exact_mod_cast (show n ≤ k.val + 1 by omega)) hpos.le
      linarith [ht.1]
    refine ⟨⟨k.val-1,by omega⟩,true,?_⟩
    simpa [cellAngle,Nat.cast_sub hk₀] using h
  · have hk₁ : k.val + 2 < n := by
      by_contra! h'
      have he := mul_le_mul_of_nonneg_right
        (show (n:ℝ) ≤ k.val + 2 by exact_mod_cast h') hpos.le
      linarith [ht.2]
    exact ⟨⟨k.val,by omega⟩,false,h⟩

namespace Core.Layout
variable (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)

def candidates (K : Body) (i : Fin m) (a : ℕ) : Set (Leg n) :=
  {M | Trajectory K M 0 ∧ (T.sample h₅ h₆ i).copies a M}

theorem encode (hK : Regular n K) (i : Fin m) {a : ℕ} (ha : 0 < a)
    (hi : (T.sample h₅ h₆ i).isolated a) :
    Nonempty (T.candidates h₅ h₆ K i a ↪ Fin n × Fin (n-2) × Bool) := by
  let D := T.candidates h₅ h₆ K i a
  have hv (M : D) := cell_of_bearing h₅ hK M.property.1
    (shiftAngle_range h₅ ha (T.pos i) (T.chord i))
    (T.copy_angles h₅ h₆ i ha hi M.property.2)
  choose j s h using hv
  refine ⟨⟨fun M => (M.val.start,j M,s M),?_⟩⟩
  intro M N e
  obtain ⟨hx,hj,hs⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  have hh := (T.copy_length h₅ h₆ i ha M.property.2).trans
    (T.copy_length h₅ h₆ i ha N.property.2).symm
  have he : bearing M.val = bearing N.val := by rw [h M,h N,hj,hs]
  apply Subtype.ext
  apply launch_unique h₅ hK M.property.1 N.property.1 hx hh
  unfold bearing at he
  change ‖outgoing M.val‖ = ‖outgoing N.val‖ at hh
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm,he,hh,side_unit (by omega),
    side_unit (by omega)]

theorem word_bound (hK : Regular n K) (i : Fin m) {a : ℕ} (ha : 0 < a)
    (hi : (T.sample h₅ h₆ i).isolated a) :
    (T.candidates h₅ h₆ K i a).Finite ∧
    (T.candidates h₅ h₆ K i a).ncard ≤ n * ((n-2)*2) := by
  obtain ⟨f⟩ := T.encode h₅ h₆ hK i ha hi
  letI := Fintype.ofInjective f f.injective
  refine ⟨Set.toFinite _,?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_le_of_injective _ f.injective

end Core.Layout
end Polygon.Transfer.Shear
