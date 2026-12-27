import Polygon.OrbitHexPhysicalMove
import Polygon.OrbitHexPhysicalVariation

/-! Strip formula (smallword).  The auxiliary reflection index for
height h at step k is (i+h)/2 + k h modulo six. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer DihedralGroup
open scoped Fin.CommRing

def strip (i h n : ℕ) : Word :=
  (List.range n).map fun k : ℕ => (↑((i+h)/2) : Label) + k*(h:Label)

lemma strip_period (i h m : ℕ) (hp : (m:Label) * (h:Label) = 0) (k : ℕ) :
    strip i h (m*k) = repeatW (strip i h m) k := by
  induction k with
  | zero => simp [strip,repeatW]
  | succ k ih =>
    have h₀ : (fun k : ℕ => (↑((i+h)/2) : Label) + k*(h:Label)) ∘ (fun x => m+x) =
        (fun k : ℕ => (↑((i+h)/2) : Label) + k*(h:Label)) := by
      funext j
      simp only [Function.comp_apply,Nat.cast_add,add_mul,hp,zero_add]
    rw [repeatW,← ih,Nat.mul_succ,Nat.add_comm]
    simp only [strip,List.range_add,List.map_append,List.map_map,h₀]

lemma repeat_snoc (u : Word) (k : ℕ) : repeatW u (k+1) = repeatW u k ++ u := by
  induction k with
  | zero => simp [repeatW]
  | succ k ih =>
    rw [repeatW,ih,← List.append_assoc]
    exact congrArg (· ++ u) ih

lemma repeat_reverse (u : Word) (k : ℕ) :
    (repeatW u k).reverse = repeatW u.reverse k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeat_snoc,List.reverse_append,ih,repeatW]

lemma repeat_map (u : Word) (f : Label → Label) (k : ℕ) :
    (repeatW u k).map f = repeatW (u.map f) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatW,List.map_append,ih,repeatW]

theorem smallword01 (b : ℕ) : (strip 4 4 (2*(12*b))).reverse = aux01 b := by
  rw [show 2*(12*b) = 6*(4*b) by ring,strip_period 4 4 6 (by decide),repeat_reverse]
  exact congrArg (fun u => repeatW u (4*b)) (show (strip 4 4 6).reverse = [0,2,4,0,2,4] by decide)

theorem smallword12 (b : ℕ) : strip 0 2 (2*(12*b)) = aux12 b := by
  rw [show 2*(12*b) = 6*(4*b) by ring,strip_period 0 2 6 (by decide)]
  exact congrArg (fun u => repeatW u (4*b)) (show strip 0 2 6 = [1,3,5,1,3,5] by decide)

theorem smallword02 (b : ℕ) :
    (strip 5 3 (2*(12*b)) ++ strip 5 5 (2*(12*b))).reverse = aux02 b := by
  rw [List.reverse_append,strip_period 5 3 2 (by decide),show 2*(12*b) = 6*(4*b) by ring,
    strip_period 5 5 6 (by decide),repeat_reverse,repeat_reverse,
    show (strip 5 5 6).reverse = [0,1,2,3,4,5] by decide,
    show (strip 5 3 2).reverse = [1,4] by decide]
  rfl

def swap02 : Group := sr 4

lemma swap02_vertex (i : Label) : perm swap02 i = 2-i := by fin_cases i <;> decide

lemma swap02_face (i : Label) : face swap02 i = 1-i := by fin_cases i <;> decide

theorem smallword_alt (b : ℕ) : (aux02 b).map (face swap02) = auxAlt b := by
  rw [aux02,auxAlt,List.map_append,repeat_map,repeat_map,
    show ([0,1,2,3,4,5] : Word).map (face swap02) = [1,0,5,4,3,2] by decide,
    show ([1,4] : Word).map (face swap02) = [0,3] by decide]

theorem last_reflected (b : ℕ) (x : space 6) :
    lastArm b false x = lastArm b true (action 6 swap02 x) := by
  have hi : swap02 * swap02 = 1 := by simp [swap02]
  have he : act swap02 (action 6 swap02 x) = x := by
    change (action 6 swap02 * action 6 swap02) x = x
    rw [← map_mul,hi,map_one]
    rfl
  change arm 2 0 (auxAlt b) x = arm 0 2 (aux02 b) (action 6 swap02 x)
  have hd (u : Label) (v : Label) (hu : perm swap02 0 = u) (hv : perm swap02 2 = v) :
      arm u v (auxAlt b) x = arm 0 2 (aux02 b) (action 6 swap02 x) := by
    subst u v
    conv_lhs => rw [← he,← smallword_alt]
    simp only [arm,unfolded_act,point_act,← map_sub,LinearIsometryEquiv.norm_map]
  exact hd 2 0 (by decide) (by decide)

end Polygon.Hexagon.Physical

