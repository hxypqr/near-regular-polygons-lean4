import Polygon.OrbitRouteJoints
import Polygon.OrbitRouteStrictCount

/-! # A strict count for the supercritical terms of the reflection expansion

An arbitrary number of inserted geometrical tip crossings cannot
produce another leading word. When there are more than m tips there
are already more than m tips at which both retarded sheets are legal. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis CutOrder
open Cone Cone.Slab
variable {n k r m l : ℕ} [NeZero n] [NeZero m] {K : Body}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {C : CornerPlan e T X} {h₅ : 5 ≤ n} {hK : Regular n K}
    {S : Shear.Selection n (canonical h₅).available (Fin m)}
    {O : Fin l → Order n m (Fin m)} (I : IsolatedWindow h₅ hK S O)

open scoped Classical in
def strictCuts (C : CornerPlan e T X) := C.cuts.filter (Strict e X)

open scoped Classical in
lemma mem_strictCuts (i : Fin (k+1)) :
    i ∈ C.strictCuts ↔ i ∈ C.cuts ∧ ∀ b, Legal (readings (e i) (X (previous i)) (X i) 0 b).1 :=
  Finset.mem_filter

open scoped Classical in
lemma strict_bijection (hc : C.cuts.card = r) :
    (Finset.univ.filter fun i => Strict e X (atSlot hc i)).card = C.strictCuts.card := by
  apply Finset.card_bij (fun i _ => atSlot hc i)
  · intro i hi
    exact (mem_strictCuts _).mpr ⟨marked hc i,(Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => (at_strict hc).injective h
  intro j hj
  obtain ⟨hu,hv⟩ := (mem_strictCuts j).mp hj
  obtain ⟨i,rfl⟩ := enumerate hc hu
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩

include I in
theorem strict_count (hm : 3 ≤ m) (ht : ∀ i, 0 < T i) (hs : ∑ i, T i = ∑ j, S.length j)
    (h : C.Located K) (hv : ¬C.Varies K) :
    m ≤ C.strictCuts.card ∧ (m < C.cuts.card → m < C.strictCuts.card) := by
  classical
  have hn : 3 ≤ n := by omega
  have G := (Tail.Fan.normal_data hn hK).self_of_nhds
  rw [regular_zero _ hK] at G
  haveI : NeZero C.cuts.card := ⟨(Finset.card_pos.mpr
    (C.nonempty (hK:=hK) hm ht hs h hv)).ne'⟩
  have hc : C.cuts.card = C.cuts.card := rfl
  obtain ⟨M,a⟩ := aligned hc h₅ hK h hv
  let s := Finset.univ.filter fun i => Strict e X (atSlot hc i)
  have hg (i) (hi : i ∉ s) : Geometric (M (i-1)) (M i) :=
    a.geometric hc h₅ G h i (fun hu => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))
  have hj := a.join hc
  have hT := (a.duration hc).trans hs
  rw [←strict_bijection hc]
  exact ⟨Grouped.minimum I M hj a.physical hT hg hm,
    Grouped.excess I M hj a.physical hT hg hm⟩

include I in
theorem excess (hm : 3 ≤ m) (ht : ∀ i, 0 < T i) (hs : ∑ i, T i = ∑ j, S.length j)
    (h : C.Located K) (hv : ¬C.Varies K) (hex : m < C.cuts.card) :
    ∃ A : Finset (Fin (k+1)), m < A.card ∧ A ⊆ C.cuts ∧
      ∀ i ∈ A, ∀ b, Legal (readings (e i) (X (previous i)) (X i) 0 b).1 := by
  exact ⟨C.strictCuts,(strict_count I hm ht hs h hv).2 hex,
    fun _ hi => ((mem_strictCuts _).mp hi).1,
    fun _ hi => ((mem_strictCuts _).mp hi).2⟩

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
