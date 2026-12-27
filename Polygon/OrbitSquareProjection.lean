import Polygon.OrbitSquareGap

/-! # Energy control of the complement of a physical doublet -/
noncomputable section
namespace Polygon.Square.System
open Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {R : Body} {B : HilbertBasis ℕ ℝ E} {I : E →L[ℝ] F}

variable [CompleteSpace E] (D : System R B I)



variable {m n : ℕ}

def pairProjection (m n : ℕ) (v : E) : E :=
  ⟪I (D.mode m n), I v⟫ • D.mode m n + ⟪I (D.mode n m), I v⟫ • D.mode n m

omit [CompleteSpace E] in
lemma defect_sine (m n : ℕ) (v : E) (k : Mode) :
    defect m n I v (D.sine k) =
    (level k - Frequency m n) * ⟪I (D.sine k), I v⟫ := by
  change ⟪v,D.sine k⟫ - Frequency m n * ⟪I v, I (D.sine k)⟫ = _
  rw [real_inner_comm,real_inner_comm (I (D.sine k)), D.sine_weak, sub_mul]

theorem reduced_defect (hs : Selected m n) (v : E) :
    D.reduced m n (defect m n I v) = v - D.pairProjection m n v := by
  obtain ⟨hm,hn,hne⟩ := hs.positive
  apply sub_eq_zero.mp
  apply D.complete
  rintro (_|i) (_|j) hi hj
  · omega
  · omega
  · omega
  let k : Mode := (i,j)
  change ⟪I (_ - (v - D.pairProjection m n v)), I (D.sine k)⟫ = 0
  rw [real_inner_comm,map_sub,map_sub,inner_sub_right,inner_sub_right,
    D.reduced_pair,D.defect_sine,pairProjection,map_add,map_smul,map_smul,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  by_cases h : level k = Frequency m n
  · have ht : (i+1 = m ∧ j+1 = n) ∨ (i+1 = n ∧ j+1 = m) := hs.isolated hi hj h
    rw [h,sub_self,zero_mul,zero_div]
    have hh : i+1 ≠ j+1 := by omega
    have ha := D.ortho hi hj hi hj
    have hb := D.ortho hi hj hj hi
    rw [if_pos ⟨rfl,rfl⟩] at ha
    rw [if_neg (fun e => hh e.1)] at hb
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [k,sine,ha,hb,mul_one,mul_zero,add_zero,zero_add,sub_self]
  · have h₁ : ¬(i+1 = m ∧ j+1 = n) := by rintro ⟨rfl,rfl⟩; exact h rfl
    have h₂ : ¬(i+1 = n ∧ j+1 = m) := by rintro ⟨rfl,rfl⟩; exact h (freq_swap ..)
    rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)]
    simp [sine,k,D.ortho hi hj hm hn,D.ortho hi hj hn hm,h₁,h₂]

theorem complement_bound (hs : Selected m n) (v : E) :
    ‖v - D.pairProjection m n v‖ ≤ (1+Square.energy m n) * ‖defect m n I v‖ := by
  rw [← D.reduced_defect hs]
  exact D.reduced_bound .. 

theorem complement_limit {α : Type} {l : Filter α} (hs : Selected m n) (v : α → E)
    (hv : Tendsto (fun t => defect m n I (v t)) l (𝓝 0)) :
    Tendsto (fun t => v t - D.pairProjection m n (v t)) l (𝓝 0) := by
  refine squeeze_zero_norm (fun t => D.complement_bound hs (v t)) ?_
  simpa using (hv.norm.const_mul (1+Square.energy m n))

end Polygon.Square.System
