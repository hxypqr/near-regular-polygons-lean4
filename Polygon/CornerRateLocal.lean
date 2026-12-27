import Polygon.CornerRateWeak
import Polygon.CornerRateNonsmooth

/-! A direction exposing a single point eventually has all its
contacts localized in any prescribed neighborhood of that point. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {X : Set Plane} {x : Plane} {r : ℝ}

lemma Figure.mesh_compact (hX : Figure X) (k : ℕ) :
    IsCompact (CornerRate.outer (meshSize k) X) := by
  let n := meshSize k
  have hn : 3 ≤ n := mesh_three k
  obtain ⟨K,hK⟩ := exists_regular hn
  let R := boxRadius X + 1
  have hp : 0 < R := by unfold R; linarith [boxRadius_nonneg X]
  have ha := (geom hn).2.2.2
  have hs : CornerRate.outer n X ⊆ (R/apothem n) • K.pts := by
    rw [halfplanes hn hK,dilation _ _ _ (by positivity : 0 < R/apothem n),
      div_mul_cancel₀ _ ha.ne',← shape_const]
    intro y hy i
    exact (hy i).trans ((le_norm_self _).trans ((support_le hX.compact hX.nonempty _
      (boxRadius_contains hX.compact)).trans (le_add_of_nonneg_right zero_le_one)))
  exact (K.compact.smul _).of_isClosed_subset (shape_closed _ _) hs

def localAngles (X : Set Plane) (x : Plane) (r : ℝ) (k : ℕ) :=
  {θ | ∀ y ∈ outer (meshSize k) X, support X θ ≤ face θ y → y ∈ ball x r}

lemma local_mono (X : Set Plane) (x : Plane) (r : ℝ) : Monotone (localAngles X x r) :=
  fun _ _ h _ ht y hy => ht y (mesh_decreasing X h hy)

lemma local_open (hX : Figure X) (x : Plane) (r : ℝ) (k : ℕ) :
    IsOpen (localAngles X x r k) := by
  let Y := outer (meshSize k) X \ ball x r
  have hc : IsCompact Y := (hX.mesh_compact k).diff isOpen_ball
  rcases Y.eq_empty_or_nonempty with he|he
  · have h : localAngles X x r k = univ := by
      apply eq_univ_of_forall
      intro θ y hy _
      by_contra hn
      exact (Set.notMem_empty y) (he ▸ (show y ∈ Y from ⟨hy,hn⟩))
    rw [h]; exact isOpen_univ
  have h : localAngles X x r k = {t | support Y t < support X t} := by
    ext θ
    obtain ⟨u,hu,hmax,hm⟩ := support_max hc he θ
    constructor
    · intro hh
      exact lt_of_not_ge fun h => hu.2 (hh u hu.1 (h.trans_eq hmax.symm))
    intro hh y hy hy'
    by_contra hn
    exact (show support Y θ < support X θ from hh).not_ge (hy'.trans (hm _ ⟨hy,hn⟩))
  rw [h]
  exact isOpen_lt (support_continuous hc) (support_continuous hX.compact)

def singleContact (X : Set Plane) (x : Plane) :=
  {θ | ∀ y ∈ X, face θ y = support X θ → y = x}

lemma single_local (hX : Figure X) (x : Plane) (hr : 0 < r) :
    singleContact X x ⊆ ⋃ k, localAngles X x r k := by
  intro θ hθ
  let F := {y | support X θ ≤ face θ y} ∩ (ball x r)ᶜ
  let V := fun k => outer (meshSize k) X ∩ F
  have hc (k) : IsCompact (V k) := (hX.mesh_compact k).inter_right
    ((isClosed_le continuous_const (face θ).continuous_of_finiteDimensional).inter
      isOpen_ball.isClosed_compl)
  by_contra hn
  have hne (k) : (V k).Nonempty := by
    have hk : ¬ ∀ y ∈ outer (meshSize k) X, support X θ ≤ face θ y → y ∈ ball x r :=
      fun h => hn (mem_iUnion.mpr ⟨k,h⟩)
    push Not at hk
    obtain ⟨y,hy,h,h'⟩ := hk
    exact ⟨y,hy,h,h'⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V
    (fun k => inter_subset_inter (mesh_decreasing X (Nat.le_succ k)) (Subset.refl _))
    hne (hc _) (fun k => (hc k).isClosed)
  have hf := (mem_iInter.mp hy 0).2
  have hyX : y ∈ X := by
    rw [← hX.mesh_inter]
    exact mem_iInter.mpr fun k => (mem_iInter.mp hy k).1
  have he := hθ y hyX (le_antisymm (hX.bound θ y hyX) hf.1)
  exact hf.2 (he.symm ▸ mem_ball_self hr)

end Polygon.CornerRate
