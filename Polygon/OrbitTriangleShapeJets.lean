import Polygon.OrbitTriangleShapeAngles

/-! Second and third one-sided heat-jet coefficients of the Euclidean
area and perimeter on the isosceles arc. -/

noncomputable section
namespace Polygon.Triangle.Shape
open Real Filter Topology Set OrbitFactor Tail
open scoped ContDiff

variable {R : Body}

lemma coeff23 {F f g h : ℝ → ℝ} {c : ℝ}
    (hF : ContDiffAt ℝ ∞ F 0) (he : F =ᶠ[𝓝 0] f)
    (hg : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (g s) s)
    (hh : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (h s) s)
    (hc : HasDerivAt h c 0) :
    Wave.coeff F 2 = h 0 / 2 ∧ Wave.coeff F 3 = c / 6 := by
  have hd : deriv f =ᶠ[𝓝 0] g := hg.mono fun _ hs => hs.deriv
  have hd' : deriv g =ᶠ[𝓝 0] h := hh.mono fun _ hs => hs.deriv
  have hcoeff (k : ℕ) : Wave.coeff F k = iteratedDeriv k f 0 / k.factorial := by
    rw [Wave.coeff, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hF.of_le (WithTop.coe_le_coe.mpr le_top)) (left_mem_Icc.mpr zero_le_one),
      he.iteratedDeriv_eq]
  constructor
  · rw [hcoeff, iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_one, hh.self_of_nhds.deriv]
    norm_num
  rw [hcoeff, iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_succ',
    hd'.iteratedDeriv_eq, iteratedDeriv_one, hc.deriv]
  norm_num

theorem area_coeff23 (hR : Regular 3 R) :
    Wave.coeff (Polygon.area ∘ path (by decide) hR shear) 2 = -Polygon.area R ∧
    Wave.coeff (Polygon.area ∘ path (by decide) hR shear) 3 = 0 := by
  let a := Polygon.area R
  have hg (s : ℝ) :
      HasDerivAt (fun t => a * (1-t^2)) (a * (0-2*s)) s := by
    simpa using ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).pow 2)).const_mul a
  have hh (s : ℝ) : HasDerivAt (fun t => a * (0-2*t)) (a * (-2)) s := by
    simpa using ((hasDerivAt_const s (0 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul 2)).const_mul a
  have ht := coeff23 (g := fun s => a * (0-2*s)) (h := fun _ => a * (-2))
    (area_path_smooth (by decide) hR shear) (area_shear hR) (Eventually.of_forall hg)
    (Eventually.of_forall hh) (hasDerivAt_const _ _)
  refine ⟨ht.1.trans ?_, ht.2.trans ?_⟩
  · unfold a; ring
  · ring

def root (s : ℝ) := √(1+s+s^2)

lemma radicand_pos (s : ℝ) : 0 < 1+s+s^2 := by
  nlinarith [sq_nonneg (s+1/2)]

lemma root_pos (s : ℝ) : 0 < root s := Real.sqrt_pos.mpr (radicand_pos s)

lemma root_diff (s : ℝ) : HasDerivAt root ((1+2*s)/(2*root s)) s := by
  have hp : HasDerivAt (fun t => 1+t+t^2) (1+2*s) s := by
    simpa using (((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)).fun_add
      ((hasDerivAt_id' s).pow 2))
  exact hp.sqrt (radicand_pos s).ne'

private lemma per_diff (s : ℝ) : HasDerivAt (fun t => 1-t+2*root t)
    (-1 + (1+2*s)/root s) s := by
  convert (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_add
    ((root_diff s).const_mul 2)) using 1 <;> try rfl
  ring

private lemma per_second (s : ℝ) : HasDerivAt (fun t => -1 + (1+2*t)/root t)
    (3/(2*root s^3)) s := by
  have hd := ((hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_id' s).const_mul 2))
  have hs := root_pos s
  convert ((hasDerivAt_const s (-1 : ℝ)).fun_add
    (hd.fun_div (root_diff s) hs.ne')) using 1 <;> try rfl
  have he : root s^2 = 1+s+s^2 := Real.sq_sqrt (radicand_pos s).le
  field_simp
  nlinarith [he]

private lemma per_third :
    HasDerivAt (fun t => 3/(2*root t^3)) (-(9/4)) 0 := by
  have h := ((root_diff 0).pow 3).const_mul 2
  convert ((hasDerivAt_const 0 (3 : ℝ)).fun_div h
    (by have := root_pos 0; change 2 * root 0 ^ 3 ≠ 0; positivity)) using 1 <;> try rfl
  norm_num [root]

theorem perimeter_coeff23 (hR : Regular 3 R) :
    Wave.coeff (Polygon.perimeter ∘ path (by decide) hR shear) 2 = 3/4 ∧
    Wave.coeff (Polygon.perimeter ∘ path (by decide) hR shear) 3 = -(3/8) := by
  have ht := coeff23 (g := fun s => -1 + (1+2*s)/root s) (h := fun s => 3/(2*root s^3))
    (Fan.perimeter_arc (by decide) hR shear).contDiffAt (perimeter_shear hR)
    (Eventually.of_forall per_diff) (Eventually.of_forall per_second) per_third
  rw [ht.1, ht.2]
  norm_num [root]

end Polygon.Triangle.Shape
