import Polygon.OrbitShearAtlasLabel

/-! The Euclidean isometry of any reflection word on the moving
marked chart. Integer powers are read as repetitions or reversals. -/
noncomputable section
namespace Polygon.Transfer.Shear.Path
open Real OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]

def mirrorIso (x : space n) (i : Fin n) : Plane ≃ᵢ Plane where
  toFun := reflectSide i x
  invFun := reflectSide i x
  left_inv _ :=  bounce_twice _ _ _
  right_inv _ :=  bounce_twice _ _ _
  isometry_toFun := Isometry.of_dist_eq fun _ _ => bounce_dist _ _ _ _

def iso (x : space n) : List (Fin n) → Plane ≃ᵢ Plane
  | [] => 1
  | i :: l => mirrorIso x i * iso x l

lemma iso_move (x : space n) (l : List (Fin n)) (p : Plane) : iso x l p = move x l p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change reflectSide i x (iso x l p) = _
    rw [ih];rfl

lemma iso_base (l : List (Fin n)) (p : Plane) : iso 0 l p = develop l p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change reflectSide i 0 (iso 0 l p) = _
    rw [ih];rfl

lemma iso_append (x : space n) (l k : List (Fin n)) :
    iso x (l ++ k) = iso x l * iso x k := by
  induction l with
  | nil => simp [iso]
  | cons i l ih => simp [iso,ih,mul_assoc]

lemma iso_reverse (x : space n) (l : List (Fin n)) : iso x l.reverse = (iso x l)⁻¹ := by
  induction l with
  | nil => simp [iso]
  | cons i l ih =>
    rw [List.reverse_cons,iso_append,ih,iso,iso,iso,mul_one,mul_inv_rev]
    rfl

def copies (l : List (Fin n)) : ℕ → List (Fin n)
  | 0 => []
  | k+1 => copies l k ++ l

lemma iso_repeat (x : space n) (l : List (Fin n)) (k : ℕ) :
    iso x (copies l k) = (iso x l)^k := by
  induction k with
  | zero => simp [copies,iso]
  | succ k ih => rw [copies,iso_append,ih,pow_succ]

def power (l : List (Fin n)) (k : ℤ) :=
  if 0 ≤ k then copies l k.natAbs else (copies l k.natAbs).reverse

lemma iso_power (x : space n) (l : List (Fin n)) (k : ℤ) :
    iso x (power l k) = (iso x l)^k := by
  unfold power
  split
  next hk =>
    rw [iso_repeat, ← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg hk]
  next hk =>
    rw [iso_reverse,iso_repeat, ← zpow_natCast, Int.natCast_natAbs,
      abs_of_neg (lt_of_not_ge hk),zpow_neg,inv_inv]

lemma smooth (hn : 3 ≤ n) (l : List (Fin n)) (p : Plane) :
    ContDiffAt ℝ 2 (fun x : space n => iso x l p) 0 := by
  induction l with
  | nil => exact contDiffAt_const
  | cons i w ih =>
    have hs : ContDiffAt ℝ 2 (movedSide i) 0 := by
      rw [funext (movedSide_eq i)]
      exact contDiffAt_const.add (delta i).contDiff.contDiffAt
    have hv := ih.sub (point_smooth i)
    have hq := (contDiffAt_const (c := (2:ℝ))).mul (hs.inner ℝ hv)
    have hd : ‖movedSide i 0‖^2 ≠ 0 := by rw [movedSide_zero,side_unit hn];norm_num
    exact ((point_smooth i).add ((hq.div (hs.norm_sq ℝ) hd).smul hs)).sub hv

end Polygon.Transfer.Shear.Path
