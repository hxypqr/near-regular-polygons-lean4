import Polygon.OrbitSquareCoordBend
import Polygon.OrbitSquareCoordLinear
import Polygon.OrbitSquareCoordArea
import Polygon.OrbitTriangleTest
import Polygon.TailArcAngleInvariant

/-! # Geometric rows in the nonlinear square coordinates -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open Real Filter Topology Set OrbitMark Low
open scoped ContDiff

variable {R : Body}

private lemma coeff_two {F f g : ℝ → ℝ} {c : ℝ} (hF : ContDiffAt ℝ ∞ F 0)
    (he : F =ᶠ[𝓝 0] f) (hg : ∀ s, HasDerivAt f (g s) s) (hc : HasDerivAt g c 0) :
    Wave.coeff F 2 = c / 2 := by
  have h : deriv f = g := funext fun s => (hg s).deriv
  rw [Wave.coeff,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (hF.of_le (WithTop.coe_le_coe.mpr le_top)) (left_mem_Icc.mpr zero_le_one),
    he.iteratedDeriv_eq,iteratedDeriv_succ',h,iteratedDeriv_one,hc.deriv]
  norm_num

private lemma bend_diff (s : ℝ) :
    HasDerivAt (fun t => 2 + 2 * √(1+t^2)) (2*s / √(1+s^2)) s := by
  have h : HasDerivAt (fun t => 1+t^2) (2*s) s := by
    simpa using ((hasDerivAt_id' s).pow 2).const_add 1
  convert (hasDerivAt_const s (2:ℝ)).fun_add
    ((h.sqrt (show 1+s^2 ≠ 0 by positivity)).const_mul 2) using 1 <;> try rfl
  ring

lemma perimeter_second (hn : 3 ≤ 4) (hR : Regular 4 R) :
    Wave.coeff (perimeter ∘ path hn hR bend) 2 = 1 := by
  have h : HasDerivAt (fun t => 2*t / √(1+t^2)) 2 0 := by
    have hp := ((hasDerivAt_id' (0:ℝ)).pow 2).const_add 1
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul 2).fun_div
      (hp.sqrt (by norm_num)) (by norm_num)
  rw [coeff_two (Tail.Fan.perimeter_arc hn hR bend).contDiffAt
    (perimeter_bend hn hR) bend_diff h]
  norm_num

lemma generator_second (i : Fin 7) :
    Wave.coeff (fun t : ℝ => generators i (t • bend)) 2 =
      if i = 1 then (1/4:ℝ) else 0 := by
  simp_rw [bend_generators]
  by_cases hi : i = 1
  · simp only [if_pos hi]
    have hd (u : ℝ) : HasDerivAt (fun t => (1/4:ℝ)*t^2) (u/2) u := by
      convert ((hasDerivAt_id' u).pow 2).const_mul (1/4:ℝ) using 1 <;> try rfl
      ring
    rw [coeff_two (by fun_prop) EventuallyEq.rfl hd ((hasDerivAt_id' 0).div_const 2)]
    norm_num
  · simp only [if_neg hi]
    rw [coeff_two (g:=fun _ => 0) (by fun_prop) EventuallyEq.rfl
      (fun s => hasDerivAt_const s (0:ℝ)) (hasDerivAt_const _ _)]
    norm_num

variable {ι : Type} [Fintype ι] (A : Invariants 4 ι)
    {D : Directions Slice ι 4}

lemma area_row (hn : 3 ≤ 4) (hR : Regular 4 R) (hD : Computes A D) :
    paperEquiv A Square.areaRow = areaRow D hn hR :=
  ((show HasRow A (area ∘ body hn hR) 1 (paperEquiv A Square.areaRow) from
    (hdet A).congr (area_marked hn hR)).geom hD).symm

set_option maxHeartbeats 1000000 in
lemma test_vector (hn : 3 ≤ 4) (hR : Regular 4 R) (hD : Computes A D) :
    ∃ y : ι → ℝ, lengthRow D hn hR y = 1 ∧ ∀ r, paperEquiv A r y = r 1 := by
  obtain ⟨Q,d,hz,hd,hQ⟩ := coords_expansion A.generates.1 A.degrees
  let y := Q 2 (fun _ => bend)
  refine ⟨y,?_,?_⟩
  · have h := evaluate_row (k:=2) A D hD hz hd hQ (Tail.Fan.perimeter_analytic hn hR)
      (fun g => Eventually.of_forall (Tail.Fan.perimeter_invariant hn hR g)) bend
      (by decide) (by decide) (.inr sum_bend)
    exact h.trans (perimeter_second hn hR)
  have hp (i : Fin 7) : P A i y = if i = 1 then (1/4:ℝ) else 0 := by
    rw [← (raw A i).geom hD]
    have h := evaluate_row (k:=2) A D hD hz hd hQ (raw A i).analytic
      (fun g => Eventually.of_forall (invariant i g)) bend
      (by decide) (by decide) (.inr sum_bend)
    exact h.trans (generator_second i)
  intro r
  rw [paperEquiv_apply]
  simp [hp]
  ring

theorem perimeter_row (hn : 3 ≤ 4) (hR : Regular 4 R) (hD : Computes A D) :
    ∃ l : ℝ, ∃ p : Fin 5 → ℝ,
      paperEquiv A (Square.perimeterRow l p) = lengthRow D hn hR := by
  obtain ⟨y,hy,ht⟩ := test_vector A hn hR hD
  obtain ⟨r,hr⟩ := (paperEquiv A).surjective (lengthRow D hn hR)
  have h1 : r 1 = 1 := by rw [← ht r,hr,hy]
  refine ⟨r 0,![r 2,r 3,r 4,r 5,r 6],?_⟩
  refine Eq.trans (congrArg (paperEquiv A) ?_) hr
  ext i
  fin_cases i <;> simp [Square.perimeterRow,h1]

end OrbitFactor.Quad.Physical
end Polygon
