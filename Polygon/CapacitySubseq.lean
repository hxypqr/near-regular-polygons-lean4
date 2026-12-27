import Polygon.CapacityGraph

/-! Extract an ordinary increasing subsequence for all sides at once. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Metric Filter
open scoped Topology

variable {n : ℕ}

def tol (j : ℕ) : ℝ := 1/((j:ℝ)+1)

def window (j : ℕ) : Set ℝ := closedBall edge (edge - tol j)

lemma tol_pos (j : ℕ) : 0 < tol j := by unfold tol; positivity

lemma window_sub (j : ℕ) : window j ⊆ Ioo (0:ℝ) 1 := by
  intro x hx
  have h := (mem_closedBall.mp hx).trans_lt (sub_lt_self _ (tol_pos j))
  rw [Real.dist_eq,abs_lt] at h
  unfold edge at h
  constructor <;> linarith

lemma extract_row {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ i in (along : Filter ℕ), P j i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P j (φ j) := by
  have he (j k : ℕ) : ∃ i, k < i ∧ P j i :=
    (((eventually_gt_atTop k).filter_mono along_le).and (h j)).exists
  choose g hg using he
  let φ : ℕ → ℕ := Nat.rec (g 0 0) (fun j i => g (j+1) i)
  refine ⟨φ,strictMono_nat_of_lt_succ (fun j => (hg (j+1) (φ j)).1),?_⟩
  rintro (_|j)
  · exact (hg 0 0).2
  · exact (hg (j+1) (φ j)).2

theorem graphs_subseq {F : Fin n → ℕ → ℝ → ℝ} (H : ∀ i, Graph (F i)) :
    ∃ (φ : ℕ → ℕ) (h : Fin n → ℝ → ℝ), StrictMono φ ∧
      ∀ i, Full (h i) ∧ TendstoLocallyUniformlyOn (F i ∘ φ) (h i) atTop (Ioo 0 1) := by
  choose h hh hlim using fun i => (H i).extract
  have hev (j : ℕ) : ∀ᶠ m in (along : Filter ℕ),
      ∀ i, ∀ y ∈ window j, dist (h i y) (F i m y) < tol j := by
    apply eventually_all.mpr
    intro i
    have hu : TendstoUniformlyOn (F i) (h i) (along : Filter ℕ) (window j) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall ..)).mp
        ((hlim i).mono (window_sub j))
    exact Metric.tendstoUniformlyOn_iff.mp hu _ (tol_pos j)
  obtain ⟨φ,hφ,hclose⟩ := extract_row hev
  refine ⟨φ,h,hφ,fun i => ⟨hh i,?_⟩⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨r,_,hre,hx',_⟩ := between hx hx
  refine ⟨ball edge r,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball.mpr hx')),?_⟩
  have ht : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually_lt_const hε,ht.eventually_lt_const (sub_pos.mpr hre)] with j hj hr
  intro y hy
  have hm : y ∈ window j := mem_closedBall.mpr ((mem_ball.mp hy).le.trans (by linarith))
  exact (hclose j i y hm).trans hj

end Polygon.Capacity.Side
