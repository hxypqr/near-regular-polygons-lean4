import Polygon.Selection

/-! From thin strips to an inscribed disk. Use a diameter and a point
far from its line. Cramer's rule puts the disk at the centroid. -/
noncomputable section
open Set Metric Real Topology Filter
namespace Polygon.Selection

def turn (x : Plane) : Plane := !₂[-x 1, x 0]
def wedge (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

lemma inner_turn (x y : Plane) : inner ℝ (turn x) y = wedge x y := by
  simp [turn,wedge,PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma turn_norm (x : Plane) : ‖turn x‖ = ‖x‖ := by
  have h : ‖turn x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [turn, Fin.sum_univ_two, add_comm]
  nlinarith [norm_nonneg x, norm_nonneg (turn x)]

lemma wedge_bound (x y : Plane) : |wedge x y| ≤ ‖x‖ * ‖y‖ := by
  simpa only [inner_turn,Real.norm_eq_abs,turn_norm] using norm_inner_le_norm (𝕜 := ℝ) (turn x) y

lemma cramer {a b : Plane} (hne : wedge a b ≠ 0) (w : Plane) :
    (wedge w b / wedge a b) • a + (wedge a w / wedge a b) • b = w := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply,smul_eq_mul]
  field_simp
  fin_cases j <;> simp [wedge] <;> ring

theorem triangle_ball {K : Body} {x y z : Plane}
    (hx : x ∈ K.pts) (hy : y ∈ K.pts) (hz : z ∈ K.pts) {r : ℝ}
    (hmax : ‖z-x‖ ≤ ‖y-x‖) (hw : r * ‖y-x‖ < |wedge (y-x) (z-x)|)
    (hr : 0 < r) : ∃ c, ball c (r/6) ⊆ K.pts := by
  let c := x + (1/3:ℝ) • (y-x) + (1/3:ℝ) • (z-x)
  refine ⟨c, ?_⟩
  intro q hq
  let a := y-x
  let b := z-x
  let w := q-c
  let d := wedge a b
  have hd : 0 < |d| := lt_of_le_of_lt (mul_nonneg hr.le (norm_nonneg _)) hw
  have hnorm : ‖w‖ ≤ r/6 := by simpa [w,dist_eq_norm] using (mem_ball.mp hq).le
  let u := wedge w b / d
  let v := wedge a w / d
  have hu : |u| < 1/6 := by
    unfold u
    rw [abs_div,div_lt_iff₀ hd]
    apply lt_of_le_of_lt (wedge_bound w b)
    exact (mul_le_mul hnorm hmax (norm_nonneg _) (by positivity)).trans_lt (by
      change _ < 1/6 * |wedge (y-x) (z-x)|
      linarith)
  have hv : |v| < 1/6 := by
    unfold v
    rw [abs_div,div_lt_iff₀ hd]
    apply lt_of_le_of_lt (wedge_bound a w)
    rw [mul_comm]
    apply (mul_le_mul_of_nonneg_right hnorm (norm_nonneg a)).trans_lt
    change r/6 * ‖y-x‖ < 1/6 * |wedge (y-x) (z-x)|
    linarith
  have hc : u • a + v • b = w := cramer (abs_pos.mp hd) w
  obtain ⟨hu1,hu2⟩ := abs_lt.mp hu
  obtain ⟨hv1,hv2⟩ := abs_lt.mp hv
  let t : Fin 3 → ℝ := ![1/3-u-v, 1/3+u, 1/3+v]
  let p : Fin 3 → Plane := ![x,y,z]
  have hcomb : ∑ i, t i • p i ∈ K.pts := by
    apply K.convex.sum_mem
    · intro i _
      fin_cases i <;> simp [t] <;> linarith
    · simp [t,Fin.sum_univ_succ]; ring
    · intro i _
      fin_cases i <;> simp [p,hx,hy,hz]
  have heq : ∑ i, t i • p i = q := by
    calc
      _ = c + (u • a + v • b) := by
        simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,add_zero]
        change (1/3-u-v) • x + ((1/3+u) • y + (1/3+v) • z) = _
        unfold a b c
        module
      _ = q := by rw [hc]; unfold w; abel
  exact heq ▸ hcomb

def StripBound : Prop :=
  ∀ (K : Body) (x v : Plane) (r : ℝ), 0 < r → ‖v‖ = 1 →
    (∀ y ∈ K.pts, |inner ℝ v (y-x)| ≤ r) → 1 ≤ 4 * r^2 * eigen K 0

lemma inradius (hb : StripBound) : Inradius := by
  intro M
  have hs : ContinuousAt (fun r : ℝ => 4*r^2*M) 0 := by fun_prop
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ 4*r^2*M < 1 := by
    have h : 4*(0:ℝ)^2*M < 1 := by norm_num
    filter_upwards [self_mem_nhdsWithin,
      (hs.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds] with r hr hu
    exact ⟨hr,hu⟩
  obtain ⟨r,hr,hu⟩ := he.exists
  refine ⟨r/6, by positivity, ?_⟩
  intro K hk
  obtain ⟨x,hx⟩ := K.nonempty
  have outside (v : Plane) (h : ‖v‖ = 1) : ∃ z ∈ K.pts, r < |inner ℝ v (z-x)| := by
    by_contra! hn
    exact hu.not_ge ((hb K x v r hr h hn).trans
      (mul_le_mul_of_nonneg_left hk (by positivity)))
  obtain ⟨y,hy,hmax⟩ := K.compact.exists_isMaxOn K.nonempty
    (show ContinuousOn (fun z => ‖z-x‖) K.pts by fun_prop)
  have hpos : 0 < ‖y-x‖ := by
    obtain ⟨v, hv, hv'⟩ := outside !₂[1,0] (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two])
    have hl : ‖v-x‖ ≤ ‖y-x‖ := hmax hv
    have hne : v-x ≠ 0 := by intro hz; rw [hz,inner_zero_right,abs_zero] at hv'; linarith
    exact (norm_pos_iff.mpr hne).trans_le hl
  obtain ⟨z,hz,hz'⟩ := outside (‖y-x‖⁻¹ • turn (y-x)) (by
    rw [norm_smul,turn_norm,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hpos.ne'])
  rw [real_inner_smul_left,inner_turn,abs_mul,abs_of_pos (inv_pos.mpr hpos),
    inv_mul_eq_div,lt_div_iff₀ hpos] at hz'
  exact triangle_ball hx hy hz (hmax hz) hz' hr

end Polygon.Selection
