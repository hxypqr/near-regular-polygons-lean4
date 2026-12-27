import Polygon.TailArcArea

/-! Exact polynomial area law for straight marked paths. -/

noncomputable section
namespace Polygon.Tail
open Set MeasureTheory Filter Topology OrbitMark OrbitFactor Physical
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body}

def areaLinear (x : space n) : ℝ :=
  ∑ i, (Fan.component i 0 0 x + Fan.component i 1 1 x) * volume.real (cell i)

def areaQuadratic (x : space n) : ℝ :=
  ∑ i, (Fan.component i 0 0 x * Fan.component i 1 1 x -
    Fan.component i 0 1 x * Fan.component i 1 0 x) * volume.real (cell i)

private lemma area_formula (hn : 3 ≤ n) (hR : Regular n R) (x : space n) (s : ℝ)
    (h : area (body hn hR (s • x)) = ∑ i, jac (s • x) i * volume.real (cell i)) :
    area (path hn hR x s) = area R + areaLinear x * s + areaQuadratic x * s^2 := by
  rw [path, h, reference_area hn hR, areaLinear, areaQuadratic, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [jac, map_smul, smul_eq_mul]
  ring

theorem area_quadratic (hn : 3 ≤ n) (hR : Regular n R) (x : space n) :
    (area ∘ path hn hR x) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => area R + areaLinear x * s + areaQuadratic x * s^2) := by
  have ht : Tendsto (fun s : ℝ => s • x) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => s • x) by fun_prop).tendsto 0
  exact (ht.eventually (area_fan hn hR)).mono fun s hs => area_formula hn hR x s hs

theorem area_segment (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ x in 𝓝 (0 : space n), ∀ s ∈ Icc (0 : ℝ) 1,
      area (path hn hR x s) = area R + areaLinear x * s + areaQuadratic x * s^2 := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (area_fan hn hR)
  filter_upwards [Metric.ball_mem_nhds (0 : space n) hε] with x hx s hs
  refine area_formula hn hR x s (h ?_)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) hs.2)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

private lemma quadratic_coeff (A B C : ℝ) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ => A + B * s + C * s^2) 0 / k.factorial =
      if k = 0 then A else if k = 1 then B else if k = 2 then C else 0 := by
  have ha : ContDiffAt ℝ k (fun _ : ℝ => A) 0 := by fun_prop
  have hb : ContDiffAt ℝ k (fun s : ℝ => B * s^1) 0 := by fun_prop
  have hc : ContDiffAt ℝ k (fun s : ℝ => C * s^2) 0 := by fun_prop
  have he : (fun s : ℝ => A + B * s + C * s^2) =
      ((fun _ => A) + (fun s => B * s^1) + (fun s => C * s^2)) := by
    funext s
    simp
  have hab : ContDiffAt ℝ k ((fun _ : ℝ => A) + (fun s : ℝ => B * s^1)) 0 := ha.add hb
  rw [he, iteratedDeriv_add hab hc, iteratedDeriv_add ha hb, iteratedDeriv_const,
    iteratedDeriv_const_mul B (by fun_prop), iteratedDeriv_const_mul C (by fun_prop),
    iteratedDeriv_pow, iteratedDeriv_pow]
  rcases k with _|⟨_|⟨_|k⟩⟩
  · norm_num [Nat.descFactorial, Nat.factorial]
  · norm_num [Nat.descFactorial, Nat.factorial]
  · norm_num [Nat.descFactorial, Nat.factorial]
  · simp

theorem area_coeff (hn : 3 ≤ n) (hR : Regular n R) (x : space n) (k : ℕ) :
    Wave.coeff (area ∘ path hn hR x) k =
      if k = 0 then area R else if k = 1 then areaLinear x else
      if k = 2 then areaQuadratic x else 0 := by
  have hs := (area_path_smooth hn hR x).of_le (m := k) (WithTop.coe_le_coe.mpr le_top)
  rw [Wave.coeff, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hs
    (left_mem_Icc.mpr zero_le_one), (area_quadratic hn hR x).iteratedDeriv_eq k]
  exact quadratic_coeff _ _ _ _

end Polygon.Tail
