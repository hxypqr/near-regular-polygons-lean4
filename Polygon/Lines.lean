import Polygon.Frame

/-! Adjacent line intersections in fixed coordinates. -/
noncomputable section
namespace Polygon.Contact
open Set Real Metric Filter Topology Tangential
open scoped RealInnerProductSpace

def det (u w : Plane) := u 0*w 1 - u 1*w 0

def cross (u w : Plane) (a b : ℝ) : Plane :=
  !₂[(a*w 1 - u 1*b) / det u w, (u 0*b - a*w 0) / det u w]

lemma dot_coord (u x : Plane) : dot u x = u 0 * x 0 + u 1 * x 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,mul_comm]

lemma cross_solves {u w : Plane} (hd : det u w ≠ 0) (a b : ℝ) :
    dot u (cross u w a b) = a ∧ dot w (cross u w a b) = b := by
  constructor <;> rw [dot_coord] <;>
    simp only [cross,Matrix.cons_val_zero,Matrix.cons_val_one,WithLp.ofLp_toLp] <;>
    field_simp <;> unfold det <;> ring

lemma joint_unique {u w : Plane} (hd : det u w ≠ 0) {x y : Plane}
    (h : dot u x = dot u y) (h' : dot w x = dot w y) : x = y := by
  simp only [dot_coord] at h h'
  apply PiLp.ext
  intro i
  apply mul_left_cancel₀ hd
  unfold det
  fin_cases i
  · change _ * (x 0) = _ * (y 0)
    linear_combination w 1 * h - u 1 * h'
  · change _ * (x 1) = _ * (y 1)
    linear_combination u 0 * h' - w 0 * h

lemma det_cont {u w : ℕ → Plane} {v z : Plane}
    (hu : Tendsto u atTop (𝓝 v)) (hw : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun i => det (u i) (w i)) atTop (𝓝 (det v z)) := by
  exact (show Continuous (fun p : Plane × Plane => det p.1 p.2) by
    unfold det; fun_prop).continuousAt.tendsto.comp (hu.prodMk_nhds hw)

lemma cross_cont {u w : ℕ → Plane} {v z : Plane} {a b : ℕ → ℝ} {r s : ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (hw : Tendsto w atTop (𝓝 z))
    (ha : Tendsto a atTop (𝓝 r)) (hb : Tendsto b atTop (𝓝 s)) (hd : det v z ≠ 0) :
    Tendsto (fun i => cross (u i) (w i) (a i) (b i)) atTop (𝓝 (cross v z r s)) := by
  have hu' (j) : Tendsto (fun i => u i j) atTop (𝓝 (v j)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).tendsto v).comp hu
  have hw' (j) : Tendsto (fun i => w i j) atTop (𝓝 (z j)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).tendsto z).comp hw
  let d := det_cont hu hw
  have h₁ := ((ha.mul (hw' 1)).sub ((hu' 1).mul hb)).div d hd
  have h₂ := (((hu' 0).mul hb).sub (ha.mul (hw' 0))).div d hd
  unfold cross
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact h₁
  · exact h₂

variable {n : ℕ} [NeZero n]

def corners (w : Fin n → Plane) (b : Fin n → ℝ) (i : Fin n) :=
  cross (w (i-1)) (w i) (b (i-1)) (b i)

theorem persistence {W : ℕ → Fin n → Plane} {B : ℕ → Fin n → ℝ}
    {w v : Fin n → Plane} {b : Fin n → ℝ}
    (hw : ∀ i, Tendsto (fun k => W k i) atTop (𝓝 (w i)))
    (hb : ∀ i, Tendsto (fun k => B k i) atTop (𝓝 (b i)))
    (hd : ∀ i, det (w (i-1)) (w i) ≠ 0) (h : Frame w b v) :
    (∀ i, Tendsto (fun k => corners (W k) (B k) i) atTop (𝓝 (v i))) ∧
    ∀ᶠ k in atTop, Frame (W k) (B k) (corners (W k) (B k)) := by
  have lim (i) : Tendsto (fun k => corners (W k) (B k) i) atTop (𝓝 (v i)) := by
    have hc := cross_cont (hw (i-1)) (hw i) (hb (i-1)) (hb i) (hd i)
    have e : cross (w (i-1)) (w i) (b (i-1)) (b i) = v i := by
      obtain ⟨ha,hb'⟩ := cross_solves (hd i) (b (i-1)) (b i)
      exact h.joint i _ _ (ha.trans (h.prev i).symm) (hb'.trans (h.start i).symm)
    rw [e] at hc
    exact hc
  refine ⟨lim,?_⟩
  have nz : ∀ᶠ k in atTop, ∀ i, det (W k (i-1)) (W k i) ≠ 0 := by
    exact eventually_all.mpr fun i =>
      (det_cont (hw (i-1)) (hw i)).eventually (eventually_ne_nhds (hd i))
  have hs : ∀ᶠ k in atTop, ∀ i j, j ≠ i → j ≠ i+1 →
      dot (W k i) (corners (W k) (B k) j) < B k i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h₁ : j = i
    · exact Eventually.of_forall fun _ e => False.elim (e h₁)
    by_cases h₂ : j = i+1
    · exact Eventually.of_forall fun _ _ e => False.elim (e h₂)
    have ht := ((hw i).inner (𝕜 := ℝ) (lim j)).eventually_lt (hb i) (h.strict i j h₁ h₂)
    exact ht.mono fun _ hh _ _ => hh
  filter_upwards [nz,hs] with k hk hs'
  refine ⟨fun i => (cross_solves (hk i) _ _).2, ?_,hs',fun i _ _ => joint_unique (hk i)⟩
  intro i
  have he : i+1-1 = i := by abel
  simpa only [corners,he] using
    (cross_solves (hk (i+1)) (B k ((i+1)-1)) (B k (i+1))).1

end Polygon.Contact
