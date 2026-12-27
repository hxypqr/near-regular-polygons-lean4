import Polygon.OrbitArmBased
import Polygon.OrbitArmAngles

/-! # Inserting a variable row in a moving list -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

variable {f g : ℕ → List (Fin n)} {r : ℝ}

lemma Varies.same (V : Varies n e f p r) (he : ∀ a, 0 < a → f a = g a) :
    Varies n e g p r := by
  obtain ⟨W,hW,hz,h⟩ := V
  refine ⟨W,hW,hz,fun a ha b x => ?_⟩
  rw [← he a ha]
  exact h a ha b x

theorem Varies.short (hn : 5 ≤ n) (V : Varies n e f p r)
    (H : Centered e p i (h+1)) (hj : h+2 ≤ n) :
    Varies n e (fun a => f a ++ row i (h+1) (4*n*a-1))
      (p ++ [i-((h+1:ℕ):Fin n)]) (r + width n h) :=
  V.step hn H hj _ (fun _ ha x => short_iso x i (h+1) ha)

theorem Varies.long (hn : 5 ≤ n) (V : Varies n e f p r)
    (H : Centered e p i (h+1)) (hj : h+2 ≤ n) :
    Varies n e (fun a => f a ++ row i (h+1) (4*n*a+1))
      (p ++ [i]) (r + width n h) :=
  V.step hn H hj _ (fun a _ x => long_iso x i (h+1) a)

theorem Varies.plain (hn : 5 ≤ n) (V : Varies n e f p r)
    (H : Centered e p i (h+1)) (hj : h+2 ≤ n) :
    Varies n e (fun a => f a ++ row i (h+1) (4*n*a)) p (r + width n h) := by
  have hh := V.step hn H hj (g:=fun a => row i (h+1) (4*n*a)) []
    (fun a _ x => by rw [full_iso,Path.iso,mul_one])
  rwa [List.append_nil] at hh

theorem Varies.five (hn : 5 ≤ n) (V : Varies n e f p r)
    (H : Centered e p i 5) :
    Varies n e (fun a => f a ++ row i 5 (if n=5 then 1 else 4*n*a-1))
      (p ++ [i-5]) (r + width n 4) := by
  by_cases h : n = 5
  · have hz : (5:Fin n) = 0 := by subst n;simpa only [Nat.cast_ofNat] using cast_period 5
    simpa only [if_pos h,last_degenerate h,add_zero,hz,sub_zero,
      show row i 5 1 = [i] from rfl] using V.fixed [i]
  · simpa only [if_neg h,show ((4+1:ℕ):Fin n) = (5:Fin n) by norm_num] using V.short (h:=4) hn H (by omega)

end Polygon.Transfer.Shear.Core.Arms
