import Polygon.OrbitRouteBlocks

/-! # Excess visits force strictly more than the critical number of genuine diffractions -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Grouped
open Real Set OrbitMark Shear Shear.Axis Shear.Billiard CutOrder
open scoped Fin.CommRing
variable {n r m k : ℕ} [NeZero n] [NeZero r] [NeZero m] {K : Body}
    {h₅ : 5 ≤ n} {hK : Regular n K}
    {S : Shear.Selection n (canonical h₅).available (Fin m)}
    {O : Fin k → Order n m (Fin m)} (I : IsolatedWindow h₅ hK S O)
    (M : Fin r → Leg n) (hj : ∀ j, (M j).finish = (M (j+1)).start)
    (hp : ∀ i, PhysicalLeg K (M i) 0)
    (ht : (∑ j, (M j).length 0) = ∑ i, S.length i)
    {s : Finset (Fin r)} (hg : ∀ j ∉ s, Geometric (M (j-1)) (M j))

include I hj hp ht hg

lemma lower (hs : s.Nonempty) : m ≤ s.card := by
  haveI : NeZero s.card := ⟨(Finset.card_pos.mpr hs).ne'⟩
  have he : s.card = s.card := rfl
  apply I.shorter (blocks M he hj hg)
  · exact fun _ => physical M hp _ _
  rw [duration,ht,sub_self,abs_zero]
  exact I.positive

theorem minimum (hm : 3 ≤ m) : m ≤ s.card := by
  by_cases hs : s.Nonempty
  · exact lower I M hj hp ht hg hs
  have hu : ∀ j ∉ ({0} : Finset (Fin r)), Geometric (M (j-1)) (M j) :=
    fun j _ => hg j (fun h => hs ⟨j,h⟩)
  have hh := lower I M hj hp ht hu (Finset.singleton_nonempty _)
  rw [Finset.card_singleton] at hh
  omega

theorem equality (he : s.card = m) : r = m := by
  obtain ⟨_,hu,_⟩ := I.critical (blocks M he hj hg) (fun _ => physical M hp _ _)
    (joins M he hj hg) (by rw [duration,ht,sub_self,abs_zero]; exact I.positive)
  have hn (i : Fin m) : between he i = 0 := by
    have h : tail M (atSlot he i) (between he i) = [] := hu i
    cases hd : between he i with
    | zero => rfl
    | succ d => rw [hd,tail] at h; contradiction
  have hh := partition he (fun _ : Fin r => (1:ℝ))
  simp [charge,hn] at hh
  exact hh.symm

theorem excess (hm : 3 ≤ m) (hex : m < r) : m < s.card := by
  refine (minimum I M hj hp ht hg hm).lt_of_ne ?_
  intro he
  exact hex.ne (equality I M hj hp ht hg he.symm).symm

end Polygon.Transfer.NormalForm.Sectors.Grouped
