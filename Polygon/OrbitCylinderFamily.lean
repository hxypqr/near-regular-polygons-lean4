import Polygon.OrbitWordParamConeRegionAssembly
import Polygon.OrbitCylinderArm

/-! # Independent changes of the inner exponent on each side -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Layout
open OrbitMark OrbitMark.Closing Filter Order
variable {n m r k : ℕ} [NeZero n] {A : Piece n → Prop}
    {D : Axis.Atlas n} {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

def SameFrame (T U : Layout n m) :=
  T.chord = U.chord ∧ T.start = U.start ∧ ∀ i, T.chord i = true → T.b i = U.b i

variable (T : Layout n m) (P : Axis.Pictures D A) (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hr : D.Reflects)

omit [NeZero n] in
theorem independent (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6) :
    ∃ B : ℕ, ∀ b : Fin m → ℕ, (∀ i, B ≤ b i) →
      ∃ U : Layout n m, T.SameFrame U ∧ ∀ i, T.chord i = false → U.b i = b i := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (targets h₅ h₆ false))
  refine ⟨B,fun b hb => ?_⟩
  let c (i : Fin m) := if T.chord i then T.b i else b i
  have hp (i : Fin m) : 0 < c i := by
    unfold c
    split
    · exact T.pos i
    · exact (hB _ (hb i)).1
  have hw (i : Fin m) : ∃ W : Compression.Target n, Matches (T.chord i) (c i) W := by
    unfold c
    split
    · exact ⟨T.target i,T.matched i⟩
    next hi =>
      rw [Bool.eq_false_iff.mpr hi]
      exact (hB _ (hb i)).2
  choose q hq using hw
  exact ⟨⟨T.chord,T.start,c,hp,q,hq⟩,
    ⟨rfl,rfl,fun i hi => (if_pos hi).symm⟩,fun i hi => if_neg (by simp [hi])⟩

theorem retwist :
    ∃ B : ℕ, ∀ x : Fin m → ℝ, (∀ i, ∃ b : ℕ, B ≤ b ∧ x i = (b:ℝ)⁻¹) →
      ∃ U : Layout n m, T.SameFrame U ∧
        ∀ i, (T.rowLabels P h₅ h₆ hr i).MatchesAt (U.rowLabels P h₅ h₆ hr i) (x i) := by
  obtain ⟨B,hB⟩ := T.independent h₅ h₆
  refine ⟨B,fun x hx => ?_⟩
  choose b hb hbx using hx
  obtain ⟨U,hU,hu⟩ := hB b hb
  refine ⟨U,hU,fun i => ?_⟩
  refine ⟨congrFun hU.1 i,congrFun hU.2.1 i,?_,?_⟩
  · rw [row_word,row_word,hU.1,hU.2.1]
  · change if T.chord i then T.b i = U.b i else x i = (U.b i:ℝ)⁻¹
    split
    next hi => exact hU.2.2 i hi
    next hi => rw [hu i (Bool.eq_false_iff.mpr hi),hbx]

variable [NeZero r] (O : Fin k → Order n r (Fin m))

/-- This hypothesis only concerns local sector propagation for positive
integer twists. The interpolation grid and the moving-arm derivatives are
constructed separately. -/
def LocalWaves (hn : 3 ≤ n) (hR : Regular n R) (hk : 0 < k) (hs : 4 ≤ r) :=
  ∀ U : Layout n m, T.SameFrame U →
    ∀ (S : Selection n A (Fin m)), S.F = U.rowLabels P h₅ h₆ hr →
      ∀ hg : ∀ i, (O i).legal S.F, ∃ (b : Cutoff) (hb : Hexagon.Packet.Away b),
        NormalForm.Sectors.RegionWindows hn hR hb (family O S h₅ (by omega) hk hg)

theorem integer_twists (hk : 0 < k) (hs : 4 ≤ r)
    (hg : ∀ i, (O i).legal (T.rowLabels P h₅ h₆ hr))
    (H : T.LocalWaves P h₅ h₆ hr O hn hR hk hs) :
    IntegerTwists hn hR (T.rowLabels P h₅ h₆ hr) O h₅ hs hk hg := by
  obtain ⟨B,hB⟩ := T.retwist P h₅ h₆ hr
  refine ⟨B,fun x hx => ?_⟩
  obtain ⟨U,hU,hm⟩ := hB x hx
  refine ⟨U.rowLabels P h₅ h₆ hr, hm, fun i => (U.rowMotion P h₅ h₆ hr i).toFirst h₅,
    fun S hf => ?_⟩
  obtain ⟨b,hb,h⟩ := H U hU S hf (by rw [hf]; exact fun i => (hg i).relabel hm)
  exact ⟨b,hb,h.approximation⟩

end Polygon.Transfer.Shear.Core.Layout
