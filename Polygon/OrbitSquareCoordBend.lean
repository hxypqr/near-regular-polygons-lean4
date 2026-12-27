import Polygon.OrbitSquareCoordPhysical

/-! # A pure alternating displacement of the marked square

In the paper's bilinear parametrization the chosen direction has u=t,
v=0 and the affine part is the identity.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Real Filter Topology Tail.Fan Finset

def bendParams : Params := ![0,0,0,-c/4,-c/4]
def bend := chart bendParams

lemma sum_bend : (∑ g : DihedralGroup 4, action 4 g bend) = 0 := by
  have hn : action 4 (DihedralGroup.r 2) bend = -bend := by
    rw [show DihedralGroup.r (2:ZMod 4) = DihedralGroup.sr 0 * DihedralGroup.sr 2 by decide,
      map_mul,Module.End.mul_apply,bend,← chart_flipU,← chart_flipV,← map_neg]
    congr 1
    ext i
    fin_cases i <;> simp [flipU,flipV,bendParams]
  let S := ∑ g : DihedralGroup 4, action 4 g bend
  have he : S = -S := by
    unfold S
    conv => lhs; rw [← Equiv.sum_comp (Equiv.mulRight (DihedralGroup.r 2))]
    simp only [Equiv.coe_mulRight,map_mul,Module.End.mul_apply,hn,map_neg,sum_neg_distrib]
  have hz : (2:ℝ) • S = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

lemma bend_coord (t : ℝ) (i : Fin 5) :
    coord i (t • bend) = t * bendParams i := by
  rw [coord,map_smul,bend,chart.symm_apply_apply,Pi.smul_apply,smul_eq_mul]

lemma bend_u (t : ℝ) : u (t • bend) = t := by
  simp [u,bend_coord,bendParams]
  linear_combination (t/2)*c_sq

lemma bend_columns (t : ℝ) :
    colA (t • bend) = frame 1 0 ∧ colB (t • bend) = frame 0 1 ∧
    cross (t • bend) = frame t 0 := by
  simp [colA,colB,cross,l,a,b,z,bend_u,v,bend_coord,bendParams]

lemma bend_generators (t : ℝ) (i : Fin 7) :
    generators i (t • bend) = if i = 1 then (1/4:ℝ)*t^2 else 0 := by
  rw [bend,← map_smul,generators_chart]
  fin_cases i <;> simp [bendParams]
  linear_combination (t^2/8)*c_sq

lemma frame_dist (s t : ℝ) : ‖frame s t‖ = √(s^2+t^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,frame_inner,pow_two,pow_two]

def sidePair (t : ℝ) : Fin 4 → ℝ × ℝ := ![(t,1),(-1-t,0),(t,-1),(1-t,0)]

set_option maxHeartbeats 800000 in
lemma bend_side (t : ℝ) (i : Fin 4) :
    displaced (t • bend) (i+1) - displaced (t • bend) i =
      frame (sidePair t i).1 (sidePair t i).2 := by
  obtain ⟨hA,hB,hC⟩ := bend_columns t
  rw [transform,transform,hA,hB,hC]
  rw [show i+1 = (![1,2,3,0] : Fin 4 → Fin 4) i by fin_cases i <;> rfl]
  ext j
  fin_cases i <;> fin_cases j <;> simp [signs,frame,sidePair] <;> ring

variable {R : Body}

lemma perimeter_bend (hn : 3 ≤ 4) (hR : Regular 4 R) :
    (perimeter ∘ path hn hR bend) =ᶠ[𝓝 (0:ℝ)] (fun t => 2 + 2 * √(1+t^2)) := by
  have ht : Tendsto (fun t : ℝ => t • bend) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • bend) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (perimeter_sum hn hR),gt_mem_nhds (show (0:ℝ)<1 by norm_num),
    lt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t h ht' ht''
  rw [Function.comp_apply,path,h]
  have hd (i : Fin 4) : dist (displaced (t • bend) i) (displaced (t • bend) (i+1)) =
      √((sidePair t i).1 ^ 2 + (sidePair t i).2 ^ 2) := by
    rw [dist_comm,dist_eq_norm,bend_side,frame_dist]
  simp only [hd,Fin.sum_univ_four]
  simp [sidePair,Real.sqrt_sq_eq_abs,abs_of_neg (show -1-t < 0 by linarith),
    abs_of_pos (show 0 < 1-t by linarith),add_comm (t^2) 1]
  ring

end OrbitFactor.Quad.Physical
end Polygon
