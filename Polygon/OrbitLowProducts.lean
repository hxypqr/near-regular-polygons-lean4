import Polygon.OrbitLowSmooth

/-! # The square of a smooth invariant has zero linear class

Replace a smooth function by its Taylor polynomial at zero. Along
each line, the error after squaring is little-oh of the top power,
so the same quotient computation as for analytic functions applies.
-/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Finset Module Asymptotics OrbitMark OrbitFactor
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {n : ℕ}

lemma analytic_degree (hp : Grid.Degree n f) : AnalyticAt ℝ f 0 := by
  induction hp with
  | const _ _ => exact analyticAt_const
  | add _ _ hf hg => exact hf.add hg
  | scale _ _ hf => exact analyticAt_const.mul hf
  | mul L _ hf => exact (L.toContinuousLinearMap.analyticAt _).mul hf

lemma analytic_jet (f : E → ℝ) (n : ℕ) : AnalyticAt ℝ (Wave.jet n f) 0 := by
  apply analytic_degree (n:=n)
  change Wave.jet n f ∈ Wave.jets E n
  exact Submodule.sum_mem _ fun j hj => Wave.degree_mono (Wave.part_degree f j)
    (Nat.le_of_lt_succ (mem_range.mp hj))

omit [FiniteDimensional ℝ E] in
lemma along_taylor (hf : ContDiffAt ℝ (n:ℕ) f 0) (x : E) :
    (fun t : ℝ => f (t • x) - Wave.jet n f (t • x)) =o[𝓝[>] 0] fun t => t^n := by
  have h := (taylor (Wave.smooth_line hf x)).mono (nhdsWithin_le_nhds
    (s:=Set.Ioi (0:ℝ)))
  simp only [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
  simp only [Wave.jet,Finset.sum_apply,Function.comp_apply,Wave.line_apply]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hf' := hf.of_le (show (j:WithTop ℕ∞) ≤ n by exact_mod_cast hj')
  rw [Wave.part_smul,← Wave.coeff_line hf' x,Wave.coeff,coeff,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (Wave.smooth_line hf' x) (Set.left_mem_Icc.mpr zero_le_one),mul_comm]

lemma square_jet (hf : ContDiffAt ℝ (n:ℕ) f 0) :
    Wave.jet n (fun x => (f x)^2) = Wave.jet n (fun x => (Wave.jet n f x)^2) := by
  have hp : ContDiffAt ℝ (n:ℕ) (Wave.jet n f) 0 := (analytic_jet f n).contDiffAt
  funext x
  rw [along (hf.pow 2),along (hp.pow 2)]
  apply extract_eq
  have ht : Tendsto (Wave.line x) (𝓝[>] 0) (𝓝 0) :=
    ((Wave.line x).continuous.tendsto' _ _ (map_zero _)).mono_left nhdsWithin_le_nhds
  have h := (along_taylor hf x).mul_isBigO
    ((((hf.continuousAt.add hp.continuousAt).tendsto).comp ht).isBigO_one ℝ)
  refine h.congr' (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
  · simp only [Function.comp_apply,Wave.line_apply,Pi.add_apply]
    ring
  · simp

variable [NeZero n] {ι : Type} [Fintype ι]

theorem projected_smooth_square (A : Invariants n ι) {f : space n → ℝ}
    (hf : ContDiffAt ℝ (n:ℕ) f 0) (h₀ : f 0 = 0)
    (hi : ∀ g x, f (action n g x) = f x) :
    A.presentationMap.project (Wave.jet n (fun x => (f x)^2)) = 0 := by
  rw [square_jet hf]
  refine projected_square A (analytic_jet f n) ?_ ?_
  · have h : f ∘ Wave.line 0 = 0 := by ext t; simp [Wave.line_apply,h₀]
    rw [along hf,h,map_zero]
  · intro g x
    have he : f ∘ Wave.line (action n g x) = f ∘ Wave.line x := by
      funext t
      simp only [Function.comp_apply,Wave.line_apply,← map_smul,hi]
    rw [along hf,he,← along hf]

variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}

set_option maxHeartbeats 1200000 in
theorem smooth_doublet_mem (Z : Tail.Contours hn hR J) (S : MarkedSeries hn hR)
    (A : Invariants n ι) (i : ℕ) (hi : Doublet R i)
    :
    A.presentationMap.project (Wave.jet n (splitting hn hR i)) ∈
      Submodule.span ℝ (S.fullRow A '' Set.Ioi 0) := by
  have hc : ContDiffAt ℝ (n:ℕ) (centre hn hR i) 0 :=
    (smooth_centre Z.disks.estimates i hi).of_le (WithTop.coe_le_coe.mpr le_top)
  have hs : ContDiffAt ℝ (n:ℕ) (splitting hn hR i) 0 :=
    (smooth_splitting Z.disks.estimates i hi).of_le (WithTop.coe_le_coe.mpr le_top)
  have he := (hi (i+1)).mpr (Or.inr rfl)
  have h₀ : centre hn hR i 0 = 0 := by
    rw [centre,roots_origin,roots_origin,he]
    ring
  have hinv (g : DihedralGroup n) (x : space n) :
      centre hn hR i (action n g x) = centre hn hR i x := by
    simp only [centre,roots,← eigen_congr (body_congr hn hR x g)]
  let f := fun x => (centre hn hR i x)^2
  have hf : ContDiffAt ℝ (n:ℕ) f 0 := hc.pow 2
  have hp : A.presentationMap.project (Wave.jet n f) = 0 := projected_smooth_square A hc h₀ hinv
  have heq : (1/2:ℝ) • (pieces n (roots hn hR) (eigen R) i 2 +
      pieces n (roots hn hR) (eigen R) (i+1) 2) =
      Wave.jet n (splitting hn hR i) + Wave.jet n f := by
    funext x
    simp only [Pi.smul_apply,Pi.add_apply,pieces,along hs x,along hf x,← map_add,← map_smul]
    apply congrArg (extract n)
    funext t
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Function.comp_apply,Wave.line_apply,
      f,splitting,centre,he]
    ring
  have hm := (Submodule.span ℝ (S.fullRow A '' Set.Ioi 0)).smul_mem
    (1/2:ℝ) (moment_mem Z S A i hi)
  rw [← map_smul,heq,map_add,hp,add_zero] at hm
  exact hm

end Transfer
end Polygon
