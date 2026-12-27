import Polygon.StrictGreen

/-! # Directional differential calculus for the two Cartesian axes -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Strict

structure Partial (i : Fin 2) (x : Plane) (f : Plane → ℝ) (a : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  along : HasDerivAt (fun r : ℝ => f (x+r • axis i)) a 0

namespace Partial
variable {i : Fin 2} {x : Plane} {a b : ℝ} {f g : Plane → ℝ}

lemma value (h : Partial i x f a) : D i f x = a := by
  have hl : HasDerivAt (fun r : ℝ => x+r • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  have hd : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • axis i) := by
    simpa using h.diff.hasFDerivAt
  exact (hd.comp_hasDerivAt (0:ℝ) hl).unique h.along

lemma const (a : ℝ) : Partial i x (fun _ => a) 0 :=
  ⟨differentiableAt_const _,hasDerivAt_const _ _⟩

lemma coord (j : Fin 2) : Partial i x (fun y => y j) (if i = j then 1 else 0) := by
  refine ⟨by fun_prop,?_⟩
  have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (axis i j)).const_add (x j)
  simpa [PiLp.add_apply,PiLp.smul_apply,axis,PiLp.single_apply,eq_comm] using hh

lemma add (hf : Partial i x f a) (hg : Partial i x g b) :
    Partial i x (fun y => f y + g y) (a+b) :=
  ⟨hf.diff.add hg.diff,hf.along.add hg.along⟩

lemma sub (hf : Partial i x f a) (hg : Partial i x g b) :
    Partial i x (fun y => f y - g y) (a-b) :=
  ⟨hf.diff.sub hg.diff,hf.along.sub hg.along⟩

lemma mul (hf : Partial i x f a) (hg : Partial i x g b) :
    Partial i x (fun y => f y * g y) (a*g x+f x*b) :=
  ⟨hf.diff.mul hg.diff,by simpa only [zero_smul,add_zero] using! hf.along.mul hg.along⟩

lemma div (hf : Partial i x f a) (hg : Partial i x g b) (hx : g x ≠ 0) :
    Partial i x (fun y => f y / g y) ((a*g x-f x*b)/(g x)^2) :=
  ⟨by
    have hd := hf.diff
    have he := hg.diff
    fun_prop,by
    simpa only [zero_smul,add_zero] using! hf.along.div hg.along (by simpa using hx)⟩

lemma log (hf : Partial i x f a) (hx : f x ≠ 0) :
    Partial i x (fun y => log (f y)) (a/f x) :=
  ⟨hf.diff.log hx,by simpa only [zero_smul,add_zero] using! hf.along.log (by simpa using hx)⟩

lemma exp (hf : Partial i x f a) :
    Partial i x (fun y => Real.exp (f y)) (Real.exp (f x)*a) :=
  ⟨hf.diff.exp,by simpa only [zero_smul,add_zero] using! hf.along.exp⟩

lemma sin (hf : Partial i x f a) :
    Partial i x (fun y => Real.sin (f y)) (Real.cos (f x)*a) :=
  ⟨hf.diff.sin,by simpa only [zero_smul,add_zero] using! hf.along.sin⟩

lemma cos (hf : Partial i x f a) :
    Partial i x (fun y => Real.cos (f y)) (-Real.sin (f x)*a) :=
  ⟨hf.diff.cos,by simpa only [zero_smul,add_zero] using! hf.along.cos⟩

lemma arctan (hf : Partial i x f a) :
    Partial i x (fun y => Real.arctan (f y)) (a/(1+(f x)^2)) :=
  ⟨hf.diff.arctan,by simpa only [zero_smul,add_zero,div_eq_mul_inv,one_mul,mul_comm _ a] using! hf.along.arctan⟩

lemma change (hf : Partial i x f a) (he : a = b) : Partial i x f b := he ▸ hf

end Partial

end CornerRate.Sector
end Polygon
