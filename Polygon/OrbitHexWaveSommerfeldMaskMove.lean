import Polygon.OrbitRouteFollowBound
import Polygon.OrbitHexWaveSommerfeldPiRotate

/-! Moving the smooth partition factors along a consecutive string of restricted waves. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open MeasureTheory Hexagon.Packet Hexagon.Packet.Spectral

lemma commute_filters (a b : FilterMask) :
    a.multiplier * b.multiplier = b.multiplier * a.multiplier := by
  ext1 v
  change a.clip (b.clip v) = b.clip (a.clip v)
  apply Lp.ext
  filter_upwards [a.clip_ae (b.clip v),b.clip_ae v,b.clip_ae (a.clip v),a.clip_ae v]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

namespace CutOrder
open scoped Fin.CommRing
open Angular
variable {n r : ℕ} [NeZero r] {s : Finset (Fin (n+1))}
    (ha : s.card = r) (M X Y : Fin (n+1) → Op)

lemma slide_slice (h : ∀ j, M (previous j) * X j = Y j * M j)
    (j : Fin (n+1)) (k : ℕ) :
    M j * (slice X (j+1) k).prod = (slice Y (j+1) k).prod * M (j+k) := by
  induction k with
  | zero => simp [slice]
  | succ k ih =>
    rw [slice_add, slice_add Y, List.prod_append, List.prod_append, ← mul_assoc, ih]
    simp only [slice,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,
      Fin.val_zero,Nat.cast_zero,add_zero,mul_one,Nat.cast_succ,←add_assoc]
    rw [add_right_comm j 1, mul_assoc _ (M _), mul_assoc _ (Y _)]
    have h' := h (j + k + 1)
    rw [previous_next] at h'
    rw [h']

lemma slide_follow (h : ∀ j, M (previous j) * X j = Y j * M j) (i : Fin r) :
    M (atSlot ha i) * (follow ha X i).prod =
    (follow ha Y i).prod * M (previous (atSlot ha (i+1))) := by
  rw [follow_slice,follow_slice,slide_slice M X Y h]
  have he := congrArg previous (arrival ha i)
  rw [previous_next] at he
  rw [he]

end CutOrder
end Polygon.Transfer.NormalForm.Sectors

