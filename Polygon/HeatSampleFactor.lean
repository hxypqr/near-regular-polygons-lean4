import Polygon.HeatSampleLower
import Polygon.HeatSampleTime
import Polygon.HeatSampleSelect
import Polygon.SharpHeat

/-! # Heat observations on the actual orbit space

Only the limiting secants of the small invariant image need to be
detected. This is important when there are more minimal generators than
observation times. No eigenvalue simplicity is required. -/
noncomputable section
namespace Polygon.HeatSample
open OrbitFactor OrbitMark Filter Topology Set Metric
variable {n : ℕ} [NeZero n] {R : Body} {ι κ : Type} [Fintype ι] [Fintype κ]

def imageBall (A : Invariants n ι) :=
  OrbitFactor.coords A.p '' closedBall (0:space n) (1/2)

def Detects (A : Invariants n ι) (a : κ → Row ι) : Prop :=
  ∀ v, ‖v‖ = 1 → LimitDirection (imageBall A) v → (∀ i, a i v = 0) → False

omit [NeZero n] [Fintype κ] in
theorem span_detects {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : κ → E →L[ℝ] ℝ)
    (hs : Submodule.span ℝ (range a) = ⊤) (v : E) (hv : v ≠ 0) :
    ∃ i, a i v ≠ 0 := by
  by_contra! h
  obtain ⟨L,hN,hL⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  have hm : L ∈ Submodule.span ℝ (range a) := by rw [hs]; exact Submodule.mem_top
  have hz : L v = 0 := by
    clear hL hN
    induction hm using Submodule.span_induction with
    | mem f hf => obtain ⟨i,rfl⟩ := hf; exact h i
    | zero => rfl
    | add x y _ _ hx hy => simp [hx,hy]
    | smul r x _ hx => simp [hx]
  exact hv (norm_eq_zero.mp (hL.symm.trans hz))

set_option maxHeartbeats 800000 in
theorem full_factor (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    {t : ℝ} (ht : 0 < t) :
    ∃ F : (ι → ℝ) → ℝ,
      HasStrictFDerivAt F ((Tail.marked_estimates hn hR).marked.fullRow A t) 0 ∧
      ∀ᶠ x in 𝓝 (0:space n), U (body hn hR x) t = F (coords A.p x) := by
  have h := (Tail.marked_estimates hn hR).expansion t ht
  have he (g : DihedralGroup n) :
      ∀ᶠ x in 𝓝 (0:space n), U (body hn hR (action n g x)) t = U (body hn hR x) t := by
    filter_upwards with x
    rw [U,U,heat,heat,eigen_congr (body_congr hn hR x g)]
  obtain ⟨F,hF,hf⟩ := factor (V:=↥(space n)) (G:=DihedralGroup n)
    A.generates A.invariant h.analyticAt he
  exact ⟨F,A.projection.derivative A.generates.1 A.degrees h hF hf,hf⟩

theorem on_image (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (t : κ → ℝ) (ht : ∀ i, 0 < t i)
    (hd : Detects A ((Tail.marked_estimates hn hR).marked.fullRow A ∘ t)) :
    ∃ C : ℝ, 0 < C ∧ ∃ S ∈ 𝓝 (0:space n), ∀ x ∈ S, ∀ y ∈ S,
      ‖coords A.p x - coords A.p y‖ ≤ C * heatError t (body hn hR x) (body hn hR y) := by
  choose F hF hf using fun i => full_factor hn hR A (ht i)
  obtain ⟨r,B,hr,hB,h⟩ := lower_on (imageBall A) F _ hF hd
  let M := (∑ i, 4*Real.pi*t i) + 1
  have hp (i) : 0 < 4*Real.pi*t i := by have := ht i; positivity
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hp i).le) one_pos
  have hc := (coords_continuous A.generates.1).tendsto 0
  rw [coords_zero] at hc
  have hu := ((eventually_all.mpr hf).and
    (hc.eventually (ball_mem_nhds _ hr))).and
      (show ∀ᶠ x in 𝓝 (0:space n), x ∈ closedBall (0:space n) (1/2) from
        closedBall_mem_nhds _ (by norm_num))
  refine ⟨B*M,mul_pos hB hM,_,hu,?_⟩
  intro x hx y hy
  rw [mul_assoc]
  have hb : 0 ≤ heatError t (body hn hR x) (body hn hR y) := norm_nonneg _
  apply h _ _ (mem_image_of_mem _ hx.2) (mem_image_of_mem _ hy.2)
    (by simpa [mem_ball] using hx.1.2) (by simpa [mem_ball] using hy.1.2) _
    (mul_nonneg hM.le hb)
  intro i
  rw [← hx.1.1 i,← hy.1.1 i,U,U,← mul_sub,abs_mul,abs_of_pos (hp i)]
  refine mul_le_mul ((Finset.single_le_sum (f:=fun j => 4*Real.pi*t j)
    (fun j _ => (hp j).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))
      ?_ (abs_nonneg _) hM.le
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (fun j => heat (body hn hR x) (t j) - heat (body hn hR y) (t j)) i

end Polygon.HeatSample
