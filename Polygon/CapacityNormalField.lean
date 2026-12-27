import Polygon.CapacityRegularChart

/-! Division by the normal distance on a straight boundary strip.
The normalized factors are averages of the ordinary derivatives
along the normal segments. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter MeasureTheory
open scoped Topology NNReal

structure NormalField (s : Set Plane) (u d : Plane → ℝ) (V : Plane → ℝ → ℝ)
    (L : ℝ≥0) : Prop where
  integrable : ∀ x ∈ s, IntervalIntegrable (V x) volume 0 1
  bounded : ∀ x ∈ s, ∀ t ∈ Icc (0:ℝ) 1, |V x t| ≤ L
  lip : ∀ t ∈ Icc (0:ℝ) 1, LipschitzOnWith L (fun x => V x t) s
  primitive : ∀ x ∈ s, ∃ U : ℝ → ℝ, U 0 = 0 ∧ U 1 = u x ∧
    ContinuousOn U (Icc 0 1) ∧ ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (d x * V x t) t

variable {s : Set Plane} {u w d : Plane → ℝ} {V W : Plane → ℝ → ℝ} {L : ℝ≥0} {c : ℝ}

def normalMean (V : Plane → ℝ → ℝ) (x : Plane) := ∫ t in (0:ℝ)..1, V x t

lemma NormalField.factor (h : NormalField s u d V L) {x : Plane} (hx : x ∈ s) :
    u x = d x * normalMean V x := by
  obtain ⟨U,h₁,h₂,hh,hd⟩ := h.primitive x hx
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hh hd
    ((h.integrable x hx).const_mul (d x))
  rw [h₂,h₁,sub_zero,intervalIntegral.integral_const_mul] at he
  exact he.symm

lemma NormalField.mean_bound (h : NormalField s u d V L) {x : Plane} (hx : x ∈ s) :
    |normalMean V x| ≤ L := by
  rw [← Real.norm_eq_abs,normalMean]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (L:ℝ)) ?_).trans_eq (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  exact h.bounded _ hx t (Ioc_subset_Icc_self ht)

lemma NormalField.mean_lip (h : NormalField s u d V L) :
    LipschitzOnWith L (normalMean V) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm_sub,normalMean,normalMean,
    ← intervalIntegral.integral_sub (h.integrable _ hx) (h.integrable _ hy)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * dist x y) ?_).trans_eq
    (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [← dist_eq_norm_sub]
  exact (h.lip t (Ioc_subset_Icc_self ht)).dist_le_mul x hx y hy

lemma NormalField.mean_lower (h : NormalField s w d W L) {x : Plane} (hx : x ∈ s)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, c ≤ W x t) : c ≤ normalMean W x := by
  simpa [normalMean] using intervalIntegral.integral_mono_on zero_le_one
    (continuous_const.intervalIntegrable 0 1) (h.integrable x hx) hl

theorem normal_chart {p : Plane} (hs : s ∈ 𝓝 p) (hd : ∀ x ∈ s, d x ≠ 0)
    (hu : NormalField s u d V L) (hw : NormalField s w d W L)
    (hl : ∀ x ∈ s, ∀ t ∈ Icc (0:ℝ) 1, c ≤ W x t) : RegularChart u w p c L := by
  refine ⟨s,normalMean V,normalMean W,d,hs,hu.mean_lip,hw.mean_lip,?_⟩
  intro x hx
  exact ⟨hd x hx,hu.factor hx,hw.factor hx,hu.mean_bound hx,hw.mean_bound hx,
    (hw.mean_lower hx (hl x hx)).trans (le_abs_self _)⟩

end Polygon.Capacity.Dirichlet
