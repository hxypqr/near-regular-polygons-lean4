import Polygon.OrbitRouteGliding
import Polygon.OrbitRouteFree

/-! # A common time window for localization of the selected arms

The window is uniform under small marked motions and includes all
reflection words up to the travel bound. At the reference polygon,
every path in the window with at most the critical number of strict
visits is one of the listed cycles. Gliding sides and vertex-free
returns are included in the exclusions. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Filter Topology OrbitMark OrbitMark.Closing Axis Billiard
variable {n m k : ℕ} [NeZero n] [NeZero m] {K : Body}

structure IsolatedWindow (h₅ : 5 ≤ n) (hK : Regular n K)
    (S : Selection n (canonical h₅).available (Fin m)) (O : Fin k → Order n m (Fin m)) where
  gap : ℝ
  positive : 0 < gap
  small : gap ≤ 1
  stable : Core.Routes hK h₅ S O
  free : ∀ᶠ x in 𝓝 (0 : space n), ∀ (p : Plane) (w : List (Fin n)),
    Period x (OrbitFactor.body (by omega) hK x) p w →
    gap ≤ |dist (Path.iso x w p) p - ∑ i, S.length i|
  nearby : ∀ᶠ x in 𝓝 (0 : space n), ∀ {r : ℕ} (p : Fin r → Piece n),
    (∀ j, ∀ M ∈ (p j).start :: (p j).rest, PhysicalLeg (OrbitFactor.body (by omega) hK x) M x) →
    |(∑ j, road x ((p j).start :: (p j).rest)) - (∑ i, S.length i)| < gap →
    flatten p ∈ chains n ((∑ i, S.length i)+1) ∧ (∑ j, (p j).len) = ∑ i, S.length i
  shorter : ∀ {r : ℕ} [NeZero r] (p : Fin r → Piece n),
    (∀ j, ∀ M ∈ (p j).start :: (p j).rest, PhysicalLeg K M 0) →
    |(∑ j, (p j).len) - (∑ i, S.length i)| < gap → m ≤ r
  critical : ∀ p : Fin m → Piece n,
    (∀ j, ∀ M ∈ (p j).start :: (p j).rest, PhysicalLeg K M 0) →
    (∀ j, (p (j-1)).finish = (p j).start.start) →
    |(∑ j, (p j).len) - (∑ i, S.length i)| < gap →
    (∑ j, (p j).len) = (∑ i, S.length i) ∧
    (∀ j, (p j).rest = []) ∧
    (∀ σ : Equiv.Perm (Fin m), (∀ j, (p (σ j)).len = (p j).len) → σ = 1) ∧
    ∃ i, (O i).legs h₅ S = fun j => (p j).start

lemma regular_zero (hn : 3 ≤ n) (hK : Regular n K) : OrbitFactor.body hn hK 0 = K := by
  have he := (nearby hn hK).self_of_nhds.region.trans (regular hn hK).region.symm
  exact (show ∀ A B : Body, A.pts = B.pts → A = B by
    rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ h
    change a = b at h
    subst b
    rfl) _ _ he

namespace Core.Arms
variable {W : Bool → Word ↥(space n)}
  (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hK : Regular n K)
  (H : ∀ c, Arms.Realized c (W c)) (T : Layout n m)
  (S : Selection n (canonical h₅).available (Fin m))
  (hf : S.F = labels h₅ h₆ hK H T)
  (O : Fin k → Order n m (Fin m))

include hf in
theorem isolated_window (hm : 3 ≤ m) (hc : Complete S.F O) :
    Nonempty (IsolatedWindow h₅ hK S O) := by
  let L := ∑ i, S.length i
  obtain ⟨a,ha,ha',hA⟩ := free_gap h₅ hK S hm
  obtain ⟨b,hb,hb',hB⟩ := piece_gap h₅ hK L
  have hr := routes h₅ h₆ hK H T S hf O hm hc
  have ref {r : ℕ} (p : Fin r → Piece n)
      (hp : ∀ j, ∀ M ∈ (p j).start :: (p j).rest, PhysicalLeg K M 0)
      (hl : |(∑ j, (p j).len) - L| < min a b) : L = ∑ j, (p j).len := by
    have hz := hB.self_of_nhds p
    rw [regular_zero _ hK,← road_flatten,reference_flatten] at hz
    exact (hz hp (hl.trans_le (min_le_right ..))).2.symm
  refine ⟨⟨min a b,lt_min ha hb,(min_le_left _ _).trans ha',hr,?_,?_,?_,?_⟩⟩
  · filter_upwards [hA] with x hx p w hw using (min_le_left _ _).trans (hx p w hw)
  · filter_upwards [hB] with x hx r p hp hl using hx _ hp (hl.trans_le (min_le_right ..))
  · intro r inst p hp hl
    by_contra! h
    exact h.ne (no_gliding h₅ h₆ hK H T S hf p hp (ref p hp hl) h.le).1
  · intro p hp hj hl
    have he := ref p hp hl
    have ht := (no_gliding h₅ h₆ hK H T S hf p hp he le_rfl).2.2
    exact ⟨he.symm,hr.exhaustive p ht hj he⟩

end Core.Arms
end Polygon.Transfer.Shear
