import Polygon.OrbitArmMovingRow
import Polygon.OrbitArmCenter

/-! # Moving outer powers in a frame given by a fixed prefix -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

variable {q : List (Fin n)} {f : ℕ → List (Fin n)} {r : ℝ}

theorem core_develop (hn : 5 ≤ n) (H : Centered e p i (h+1)) (z : Plane) :
    develop (based p (coreList i (h+1))) z = z + (n*circumference n h) • e := by
  let g := Path.iso 0 p
  have hu : develop p (g⁻¹ z) = z := by rw [← Path.iso_base];exact g.apply_symm_apply z
  rw [← Path.iso_base,based,Path.iso_append,Path.iso_append,Path.iso_reverse]
  change g (Path.iso 0 _ (g⁻¹ z)) = _
  rw [Path.iso_base (coreList i (h+1)),coreList,Core.full hn,center_normal hn]
  rw [show ∀ y, g y = develop p y from Path.iso_base p]
  have hd := frame_diff hn p (g⁻¹ z + (n:ℝ) • (circumference n h • center i (h+1))) (g⁻¹ z)
  rw [add_sub_cancel_left,map_smul,map_smul,hu,show frame p (center i (h+1)) = e from H,
    smul_smul] at hd
  simpa only [smul_smul] using (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)

def Varies (n : ℕ) [NeZero n] (e : Plane) (f : ℕ → List (Fin n)) (p : List (Fin n)) (r : ℝ) :=
  ∃ W : Word ↥(space n), Outer n e W r ∧ W.wind (0,0) = 1 ∧
    ∀ a : ℕ, 0 < a → ∀ b : ℕ, ∀ x : space n,
      Develops x (W.wind (a,b))
        (fun t : ℝ => Path.iso (t • x) (f a) * (Path.iso (t • x) p)⁻¹)

lemma start (e : Plane) (p : List (Fin n)) : Varies n e (fun _ => p) p 0 := by
  refine ⟨.fixed 1,.fixed _,rfl,?_⟩
  intro a ha b x
  simp only [Word.wind,mul_inv_cancel]
  exact Develops.one x

lemma Varies.fixed (V : Varies n e f p r) (q : List (Fin n)) :
    Varies n e (fun a => f a ++ q) (p ++ q) r := by
  obtain ⟨W,hW,hz,h⟩ := V
  refine ⟨W,hW,hz,?_⟩
  intro a ha b x
  simpa only [Path.iso_append,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using h a ha b x

theorem Varies.step (hn : 5 ≤ n) (V : Varies n e f p r)
    (H : Centered e p i (h+1)) (hj : h+2 ≤ n)
    {g : ℕ → List (Fin n)} (q : List (Fin n))
    (he : ∀ a : ℕ, 0 < a → ∀ x : space n, Path.iso x (g a) =
      Path.iso x (coreList i (h+1))^(2*a) * Path.iso x q) :
    Varies n e (fun a => f a ++ g a) (p ++ q) (r + width n h) := by
  obtain ⟨W,hW,hz,hf⟩ := V
  let A := based p (coreList i (h+1))
  have ht : Path.Translation A := by
    intro z
    dsimp only [A]
    rw [core_develop hn H,core_develop hn H,zero_add]
  let c := cross n h hj true
  have hv : (Path.atom A).v = c.distance • e := by
    change develop A 0 = _
    rw [show develop A 0 = _ from core_develop hn H 0,zero_add]
    rfl
  refine ⟨.join W (.loops (c.number,0) (.fixed (Path.atom A))),
    ?_,by simp [Word.wind,hz],?_⟩
  · simpa [c,cross,Crossing.shift] using Outer.join hW (Outer.pass c _ hv)
  intro a ha b x
  have hd := (Path.develops (by omega : 3 ≤ n) ht x).zpow ((2*a:ℕ):ℤ)
  rw [zpow_natCast,zpow_natCast] at hd
  have ha' := (hf a ha b x).mul hd
  rw [Word.wind,Word.wind,Word.wind]
  change Develops x (W.wind _ * (Path.atom A) ^ ((2:ℤ)*a+0*b)) _
  rw [zero_mul,add_zero,show (2:ℤ)*a = ((2*a:ℕ):ℤ) by push_cast;rfl,zpow_natCast]
  convert ha' using 1
  funext t
  simp only [Pi.mul_apply,Pi.pow_apply,Path.iso_append,he a ha,A,based_power]
  group

end Polygon.Transfer.Shear.Core.Arms
