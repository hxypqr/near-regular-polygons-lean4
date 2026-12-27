import Polygon.OrbitShearCoreNested

/-! Concrete reflection-list labels for both arm types. The result
is a development with the indicated endpoints and variation. Using
it as a billiard orbit still requires a physical itinerary or a
comparison with the path in its marked homotopy class. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real Filter OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n] {A : Piece n → Prop} {D : Axis.Atlas n}
  {U : Compression.Target n} {b : ℕ} {c : Bool}

def loops (hn : 5 ≤ n) (c : Bool) (i : Fin n) := (winding hn c i).choose

lemma readable (hn : 5 ≤ n) (c : Bool) (i : Fin n) :
    Path.literal (decoder n) (loops hn c i) := (winding hn c i).choose_spec.1

lemma balanced (hn : 5 ≤ n) (c : Bool) (i : Fin n) :
    Wind c i (loops hn c i) := (winding hn c i).choose_spec.2

def arm (P : Axis.Pictures D A) (hn : 5 ≤ n) (hne : n ≠ 6) (hR : D.Reflects)
    (hm : Matches c b U) (hb : 0 < b) (i : Fin n) : Label n A :=
  Path.label P hn hne hR hm hb (readable hn c i) (balanced hn c i)

def motion (P : Axis.Pictures D A) (hn : 5 ≤ n) (hne : n ≠ 6) (hR : D.Reflects)
    (hm : Matches c b U) (hb : 0 < b) (i : Fin n) :
    (arm P hn hne hR hm hb i).Motion :=
  Path.label_motion P hn hne hR hm hb (readable hn c i) (balanced hn c i)

theorem reduced (P : Axis.Pictures D A) (hn : 5 ≤ n) (hne : n ≠ 6) (hR : D.Reflects)
    (hm : Matches c b U) (hb : 0 < b) (i : Fin n) (a : ℕ) :
    ((arm P hn hne hR hm hb i).leg a).word.IsChain (· ≠ ·) :=
  Path.no_repeat hn hb (readable hn c i) (balanced hn c i) a

/-- There is one fixed nested word for each arm, valid for every
sufficiently large inner exponent. -/
theorem arms (P : Axis.Pictures D A) (hn : 5 ≤ n) (hne : n ≠ 6) (hR : D.Reflects)
    (c : Bool) (i : Fin n) :
    ∀ᶠ k : ℕ in atTop, ∃ L : Label n A, L.chord = c ∧ L.b = k ∧ L.j = i ∧
      L.word = loops hn c i ∧ Nonempty L.Motion ∧
      ∀ a, (L.leg a).word.IsChain (· ≠ ·) := by
  filter_upwards [targets hn hne c,eventually_gt_atTop 0] with k hk hpos
  obtain ⟨U,hU⟩ := hk
  exact ⟨arm P hn hne hR hU hpos i,rfl,rfl,rfl,rfl,
    ⟨motion P hn hne hR hU hpos i⟩,reduced P hn hne hR hU hpos i⟩

end Polygon.Transfer.Shear.Core
