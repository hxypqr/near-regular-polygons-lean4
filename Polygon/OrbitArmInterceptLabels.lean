import Polygon.OrbitArmInterceptFirst
import Polygon.OrbitArmPulseTest

/-! # Physical labels and independent variation of the inner twists -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing Axis
variable {n m : ℕ} [NeZero n] {K : Body} {W : Bool → Word ↥(space n)}
  (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hK : Regular n K)
  (H : ∀ c, Realized c (W c)) (T : Layout n m)

def labels (i : Fin m) : Label n (canonical h₅).available :=
  (canonical h₅).edgePictures.label h₅ h₆ (canonical_reflects h₅)
    (T.matched i) (T.pos i) 0 (W (T.chord i))
    ((H (T.chord i)).leg h₅ hK (T.pos i)) (H (T.chord i)).wind
    (fun _ ha => ((H (T.chord i)).leg_spec h₅ hK (T.pos i) ha).2.2)

lemma labels_first (i : Fin m) : (labels h₅ h₆ hK H T i).First :=
  first _ h₅ rfl (H (T.chord i))
    (fun _ ha => ((H (T.chord i)).leg_spec h₅ hK (T.pos i) ha).1)

lemma labels_strip (hn : 3 ≤ n) (i : Fin m) (hi : T.chord i = false) :
    (labels h₅ h₆ hK H T i).Strip hn :=
  strip_of_printed h₅ hn _ hi ((H (T.chord i)).strip hi)

lemma labels_trajectory (i : Fin m) {a : ℕ} (ha : 0 < a) :
    Billiard.Trajectory K ((labels h₅ h₆ hK H T i).leg a) 0 :=
  ((H (T.chord i)).leg_spec h₅ hK (T.pos i) ha).2.1

lemma labels_word (i : Fin m) {a : ℕ} (ha : 0 < a) :
    ((labels h₅ h₆ hK H T i).leg a).word = itinerary n (T.chord i) a (T.b i) :=
  ((H (T.chord i)).leg_spec h₅ hK (T.pos i) ha).1

theorem retwist :
    ∃ B : ℕ, ∀ x : Fin m → ℝ, (∀ i, ∃ b : ℕ, B ≤ b ∧ x i = (b:ℝ)⁻¹) →
      ∃ U : Layout n m, T.SameFrame U ∧
        ∀ i, (labels h₅ h₆ hK H T i).MatchesAt (labels h₅ h₆ hK H U i) (x i) := by
  obtain ⟨B,hB⟩ := T.independent h₅ h₆
  refine ⟨B,fun x hx => ?_⟩
  choose b hb hbx using hx
  obtain ⟨U,hU,hu⟩ := hB b hb
  refine ⟨U,hU,fun i => ⟨congrFun hU.1 i,rfl,congrArg W (congrFun hU.1 i),?_⟩⟩
  change if T.chord i then T.b i = U.b i else x i = (U.b i:ℝ)⁻¹
  split
  next hi => exact hU.2.2 i hi
  next hi => rw [hu i (Bool.eq_false_iff.mpr hi),hbx]

end Polygon.Transfer.Shear.Core.Arms
