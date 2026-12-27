import Polygon.CapacityStationary

/-! Recursive selection and the weak equations of the selected
directions. -/
noncomputable section
namespace Polygon.Capacity.Maximal
open Filter Set Metric Topology
open scoped RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : E →L[ℝ] H} {u : ℕ → E}

def Chain (T : E →L[ℝ] H) (u : ℕ → E) : Prop :=
  ∀ n, Best T (fun i : Fin n => u i.val) (u n)

theorem Chain.orthogonal (h : Chain T u) {i j : ℕ} (hne : i ≠ j) :
    ⟪u i,u j⟫ = 0 := by
  rcases lt_or_gt_of_ne hne with h₁|h₁
  · exact (h j).1 ⟨i,h₁⟩
  rw [real_inner_comm]
  exact (h i).1 ⟨j,h₁⟩

theorem Chain.orthonormal (h : Chain T u) : Orthonormal ℝ u :=
  ⟨fun n => (h n).2.1,fun _ _ hne => h.orthogonal hne⟩

theorem Chain.decreasing (h : Chain T u) : Antitone (fun i => ‖T (u i)‖^2) := by
  intro i j hij
  have hh := (h i).2.2 (u j) (fun a => h.orthogonal (a.isLt.trans_le hij).ne)
  rwa [(h j).2.1,one_pow,mul_one] at hh

theorem Chain.positive (h : Chain T u) (hi : Function.Injective T) (j : ℕ) :
    0 < ‖T (u j)‖^2 := by
  apply sq_pos_of_pos
  rw [norm_pos_iff]
  intro he
  have hz := hi (he.trans (map_zero T).symm)
  have hh := (h j).2.1
  simp [hz] at hh

variable [CompleteSpace E] [CompleteSpace H]

theorem Chain.mode (h : Chain T u) (j : ℕ) : Mode T (u j) := by
  induction j using Nat.strong_induction_on with
  | h j ih => exact (h j).mode fun i => ih i.val i.isLt

variable [TopologicalSpace.SeparableSpace E]

theorem select (hc : IsCompactOperator T) (hi : Function.Injective T)
    (hn : ∀ n, ∀ v : Fin n → E, ∃ w, Perp v w ∧ ‖w‖ = 1) :
    ∃ u, Chain T u := by
  choose f hf using fun n (v : Fin n → E) => attain hc hi v (hn n v)
  let F (n : ℕ) (g : (m : ℕ) → m < n → E) := f n (fun i => g i.val i.isLt)
  let u := Nat.strongRec (motive := fun _ => E) F
  refine ⟨u,fun n => ?_⟩
  have he : u n = f n (fun i => u i.val) := Nat.strongRec_eq F n
  rw [he]
  exact hf _ _

theorem Chain.total (h : Chain T u) (hc : IsCompactOperator T) (hi : Function.Injective T)
    (x : E) (hx : ∀ j, ⟪u j,x⟫ = 0) : x = 0 := by
  obtain ⟨φ,y,hφ,_,ht⟩ := compact_subseq hc u (M := 1) (fun j => (h j).2.1.le)
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  have hz : ⟪T y,T y⟫ = 0 := tendsto_nhds_unique (ht.inner ht')
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => by
      change 0 = ⟪T (u (φ i)),T (u (φ (i+1)))⟫
      rw [h.mode,h.orthogonal (hφ (Nat.lt_succ_self i)).ne,mul_zero]))
  have hl := ge_of_tendsto ((ht.norm.pow 2).mul_const (‖x‖^2))
    (Eventually.of_forall fun i => (h (φ i)).2.2 x (fun j => hx j.val))
  rw [inner_self_eq_zero.mp hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at hl
  apply hi
  rw [map_zero]
  exact norm_eq_zero.mp (by nlinarith)

end Polygon.Capacity.Maximal
