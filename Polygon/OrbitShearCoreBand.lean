import Polygon.OrbitShearCoreArms
import Polygon.OrbitBandPhysical

/-! For the nested core constructions the regular-angle band formula
only needs a physical wave-window verification. No moving-endpoint
hypothesis remains in this implication. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
  {D : Axis.Atlas n} {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

/-- The prescribed arm type, base vertex and inner twist for each
label. The outer twists are selected successively by Prefix.extend. -/
structure Layout (n m : ℕ) where
  chord : Fin m → Bool
  start : Fin m → Fin n
  b : Fin m → ℕ
  pos : ∀ i, 0 < b i
  target : Fin m → Compression.Target n
  matched : ∀ i, Matches (chord i) (b i) (target i)

open Filter in
omit [NeZero n] in
theorem layout (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (c : Fin m → Bool) (j : Fin m → Fin n) :
    ∀ᶠ b : ℕ in atTop, ∃ T : Layout n m,
      T.chord = c ∧ T.start = j ∧ T.b = fun _ => b := by
  filter_upwards [targets h₅ h₆ false,targets h₅ h₆ true,eventually_gt_atTop 0]
    with b h₁ h₂ hp
  have ht (i : Fin m) : ∃ U : Compression.Target n, Matches (c i) b U := by
    cases c i
    · exact h₁
    · exact h₂
  choose U hU using ht
  exact ⟨⟨c,j,fun _ => b,fun _ => hp,U,hU⟩,rfl,rfl,rfl⟩

def Layout.labels (T : Layout n m) (P : Axis.Pictures D A) (h₅ : 5 ≤ n)
    (h₆ : n ≠ 6) (hr : D.Reflects) : Fin m → Label n A :=
  fun i => arm P h₅ h₆ hr (T.matched i) (T.pos i) (T.start i)

def Layout.motion (T : Layout n m) (P : Axis.Pictures D A) (h₅ : 5 ≤ n)
    (h₆ : n ≠ 6) (hr : D.Reflects) (i : Fin m) :
    ((T.labels P h₅ h₆ hr) i).Motion :=
  Core.motion P h₅ h₆ hr (T.matched i) (T.pos i) (T.start i)

theorem Layout.band (T : Layout n m) (P : Axis.Pictures D A) (h₅ : 5 ≤ n)
    (h₆ : n ≠ 6) (href : D.Reflects) {B : Fin k → Order n r (Fin m)}
    {hr : 3 ≤ r} {hk : 0 < k} {h : ∀ j, (B j).legal (T.labels P h₅ h₆ href)}
    (H : Order.LocalTrace (T.labels P h₅ h₆ href) B hn hR h₅ hr hk h)
    (d : ℕ) (p : Fin m → ℝ) (hp : Order.RegularAt (T.labels P h₅ h₆ href) B p) :
    BandProof hn hR d (Order.expression B (T.labels P h₅ h₆ href) d p) :=
  H.band h₆ (T.motion P h₅ h₆ href) d p hp

end Polygon.Transfer.Shear.Core
