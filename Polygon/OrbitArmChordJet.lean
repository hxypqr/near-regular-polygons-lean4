import Polygon.OrbitArmPeriodJet
import Polygon.OrbitArmReverse
import Polygon.OrbitArmLargeTurns
import Polygon.OrbitShearCoreWidths

/-! # The actual first-order motion of a repeated chord period

The fixed terminal pairs point against the inner axis. Reverse the
whole varying period, then apply the negative inner winding number.
The two inversions cancel for every integer exponent, in the group of
first-order developments as well as at the reference polygon. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {f : ℕ → List (Fin n)}
    {p : List (Fin n)} {r : ℝ}

def ChordJet (n : ℕ) [NeZero n] (f : ℕ → List (Fin n)) (k : ℕ) : Prop :=
  ∃ W : Word ↥(space n), W.wind (0,0) = 1 ∧
    Nested n (axis true (0:Fin n)) (innerAxis true (0:Fin n)) W 0 (width n k) ∧
    ∀ a : ℕ, 0 < a → ∀ b : ℕ, ∀ x : space n,
      Develops x (W.wind (a,b)) (fun t : ℝ => Path.iso (t • x) (copies (f a) (2*b)))

lemma chord_jet (hn : 5 ≤ n) (hk : k+2 ≤ n)
    (V : Varies n (axis true (0:Fin n)) f p r) (hp : Path.Translation p)
    (hv : (Path.atom p).v = -((n*circumference n k) • innerAxis true (0:Fin n)))
    (hr : -r = transverse (axis true (0:Fin n))
      ((n*circumference n k) • innerAxis true (0:Fin n))) :
    ChordJet n f k := by
  obtain ⟨U,hU,h₀,hm⟩ := V.period hn hp
  obtain ⟨W,hW,hw⟩ := hU.reverse
  let c := cross n k hk true
  have hd : (W.eval (0,0)).v = c.distance • innerAxis true (0:Fin n) := by
    have he := W.eval_wind (0,0)
    simp only [Int.cast_zero] at he
    rw [he,hw,h₀]
    change (-1:ℝ) • (Path.atom p).v = _
    rw [hv,neg_one_smul,neg_neg]
    rfl
  rw [hr] at hW
  have hnest := Nested.inner c hW hd
  have hshift : c.shift = width n k := by simp [c,cross,Crossing.shift]
  rw [hshift] at hnest
  refine ⟨_,by simp [Word.wind],hnest,?_⟩
  intro a ha b x
  rw [Word.wind,hw]
  have hpow : (0:ℤ)*a + -c.number*b = -((2*b:ℕ):ℤ) := by
    simp [c,cross]
  rw [hpow,zpow_neg,inv_zpow,inv_inv,zpow_natCast]
  exact copies_develop (hm a ha b x) (2*b)

lemma chord_pair (hn : 5 ≤ n) (i : Fin n) (k : ℕ)
    (h : turn (((k+1:ℕ):ℝ)*Twist.angle n) (OrbitMark.side i) = innerAxis true (0:Fin n)) :
    (Path.atom (blocks (pairList i (i+((k+1:ℕ):Fin n))) n)).v =
      -((n*circumference n k) • innerAxis true (0:Fin n)) := by
  have hc : circumference n k =
      2*cos (Twist.angle n) * Unfolding.chord (Twist.angle n) (k+1) := by
    rw [circumference,Unfolding.chord_succ,Twist.angle]
    ring
  rw [pairs_vector hn,← neg_sub (normal (i+((k+1:ℕ):Fin n))) (normal i),
    span hn,h,hc,smul_neg,smul_smul]

lemma chord_large (hn : 5 ≤ n) :
    ChordJet n (fun a => blocks (largeBlock (4*n*a)) n) 2 := by
  apply chord_jet hn (by omega) (large_turns hn n).1 (pairs_translation hn _ _)
  · have h : turn (((2+1:ℕ):ℝ)*Twist.angle n) (OrbitMark.side (0:Fin n)) =
        innerAxis true (0:Fin n) := by
      rw [innerAxis,axis,turn_comp,tilt,initial,if_pos rfl,if_pos rfl]
      congr 1
      push_cast
      ring
    have hh := chord_pair hn 0 2 h
    rwa [show (0:Fin n)+((2+1:ℕ):Fin n) = 3 by push_cast;ring] at hh
  · rw [transverse_core hn,tilt,if_pos rfl,circ_two hn,mul_neg]

lemma chord_small (hn : 5 ≤ n) :
    ChordJet n (fun a => blocks (smallBlock (4*n*a)) n) 0 := by
  apply chord_jet hn (by omega) (small_turns hn n).1 (pairs_translation hn _ _)
  · have h : turn (((0+1:ℕ):ℝ)*Twist.angle n) (OrbitMark.side (1:Fin n)) =
        innerAxis true (0:Fin n) := by
      rw [show (1:Fin n) = 0+1 by simp,Shear.side_next hn,turn_comp,
        innerAxis,axis,turn_comp,tilt,initial,if_pos rfl,if_pos rfl]
      congr 1
      push_cast
      ring
    have hh := chord_pair hn 1 0 h
    rwa [show (1:Fin n)+((0+1:ℕ):Fin n) = 2 by push_cast;ring] at hh
  · rw [transverse_core hn,tilt,if_pos rfl,circ_zero hn,chord_strips,mul_neg]

end Polygon.Transfer.Shear.Core.Arms
