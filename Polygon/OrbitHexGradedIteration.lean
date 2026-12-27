import Polygon.OrbitHexPhysicalJet

/-! A periodic block translates the endpoint and fixes vertical changes
of velocity. Its iterates on a first jet are therefore quadratic, with
coefficients read from the first two iterates. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitMark Transfer Physical Real

abbrev State := Plane × Plane

def hit (x : space 6) (i : Label) (a : State) : State :=
  (fire i a.1,rate i x a.1 a.2)

def applyWord (x : space 6) : Word → State → State
  | [] => id
  | i :: w => fun s => hit x i (applyWord x w s)

lemma apply_first (x : space 6) (w : Word) (s : State) :
    (applyWord x w s).1 = run w s.1 := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [applyWord,hit,ih,run]

lemma apply_velocity (x : space 6) (w : Word) (j : Label) :
    applyWord x w (vertex 6 j,read j x) = (run w (vertex 6 j),velocity j x w) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [applyWord,hit,ih,run,velocity]

lemma apply_append (x : space 6) (w z : Word) (s : State) :
    applyWord x (w++z) s = applyWord x w (applyWord x z s) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append,applyWord,ih]

lemma fst_scale (t : ℝ) (s : State) : (t • s).1 = t • s.1 := rfl
lemma snd_scale (t : ℝ) (s : State) : (t • s).2 = t • s.2 := rfl

set_option maxHeartbeats 800000 in
lemma hit_affine (x : space 6) (i : Label) (s t : State) (a : ℝ) :
    hit x i (s + a • (t-s)) = hit x i s + a • (hit x i t - hit x i s) := by
  apply Prod.ext
  · simp only [hit,Prod.fst_add,fst_scale,Prod.fst_sub,fire_eq,
      inner_sub_right,inner_add_right,real_inner_smul_right]
    module
  · simp only [hit,Prod.fst_add,fst_scale,Prod.fst_sub,Prod.snd_add,snd_scale,
      Prod.snd_sub,rate,inner_sub_right,inner_add_right,real_inner_smul_right]
    module

lemma apply_affine (x : space 6) (w : Word) (s t : State) (a : ℝ) :
    applyWord x w (s+a • (t-s)) = applyWord x w s + a • (applyWord x w t - applyWord x w s) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [applyWord,ih,hit_affine]

lemma hit_vertical (x : space 6) (i : Label) (s : State) (p q : Plane) :
    hit x i (s+(0,p-q)) = hit x i s + (0,fire i p-fire i q) := by
  apply Prod.ext
  · simp [hit]
  · simp only [hit,Prod.fst_add,Prod.snd_add,add_zero,rate,fire_eq,inner_sub_right,inner_add_right]
    module

lemma apply_vertical (x : space 6) (w : Word) (s : State) (p q : Plane) :
    applyWord x w (s+(0,p-q)) = applyWord x w s + (0,run w p-run w q) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [applyWord,ih,hit_vertical,run]

lemma lat_surj (p : Plane) : ∃ a b, p = lat a b := by
  refine ⟨p 0-p 1 / √3,2*p 1 / √3,?_⟩
  ext j
  fin_cases j <;> simp [lat] <;> field_simp; ring

lemma translate {w : Word} {c d : ℝ} (h : Moves w c d) (p : Plane) :
    run w p = p + lat c d := by
  obtain ⟨a,b,rfl⟩ := lat_surj p
  rw [h,lat_add]

lemma fixed_vertical {w : Word} {c d : ℝ} (h : Moves w c d) (x : space 6)
    (s v : State) (hv : v.1 = 0) :
    applyWord x w (s+v) = applyWord x w s + v := by
  have he := apply_vertical x w s v.2 0
  rw [translate h,translate h,sub_zero,zero_add,add_sub_cancel_right,
    show ((0:Plane),v.2) = v by rw [← hv]] at he
  exact he

def extrap (s t u : State) (n : ℕ) :=
  s + (n:ℝ) • (t-s) + ((n:ℝ)*((n:ℝ)-1)/2) • (u-t-(t-s))

lemma extrapolate {w : Word} {c d : ℝ} (h : Moves w c d) (x : space 6)
    (s : State) (n : ℕ) :
    applyWord x (repeatW w n) s = extrap s (applyWord x w s)
      (applyWord x w (applyWord x w s)) n := by
  let t := applyWord x w s
  let u := applyWord x w t
  have ht : t.1 = s.1 + lat c d := (apply_first _ _ _).trans (translate h _)
  have hu : u.1 = t.1 + lat c d := (apply_first _ _ _).trans (translate h _)
  have hz (r : ℝ) : (r • (u-t-(t-s))).1 = 0 := by
    simp only [fst_scale,Prod.fst_sub,hu,ht]
    rw [add_sub_cancel_left,add_sub_cancel_left,sub_self,smul_zero]
  change applyWord x (repeatW w n) s = extrap s t u n
  induction n with
  | zero => simp [repeatW,applyWord,extrap]
  | succ n ih =>
    rw [repeatW,apply_append,ih,extrap,extrap,fixed_vertical h _ _ _ (hz _),apply_affine]
    change t + (n:ℝ) • (u-t) + _ = _
    push_cast
    module

end Polygon.Hexagon.Graded

