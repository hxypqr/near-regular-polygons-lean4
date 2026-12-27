import Mathlib

/-! # Uniform orbit products from algebra generation

Expand the product over subsets and average over the second variable.
Each coefficient of this expansion is then invariant. Generation in the
algebra of polynomial functions suffices for the Lipschitz estimate.
-/

noncomputable section
namespace Polygon
namespace OrbitMetric
open Finset

variable {G V ι : Type} [Group G] [Fintype G] [Fintype ι]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (ρ : G →* (V →ₗ[ℝ] V)) (p : ι → V → ℝ)

def polys (V : Type) [AddCommGroup V] [Module ℝ V] : Subalgebra ℝ (V → ℝ) :=
  Algebra.adjoin ℝ (Set.range fun L : V →ₗ[ℝ] ℝ => (⇑L : V → ℝ))

def Generates : Prop :=
  (∀ i, p i ∈ polys V) ∧
    ∀ F ∈ polys V, (∀ g z, F (ρ g z) = F z) → F ∈ Algebra.adjoin ℝ (Set.range p)

def gap (x y : V) := ‖fun i => p i x - p i y‖

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem gap_nonneg (x y : V) : 0 ≤ gap p x y := norm_nonneg _

private theorem continuous_poly {f : V → ℝ} (h : f ∈ polys V) : Continuous f := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨L,rfl⟩ := hx
    exact L.continuous_of_finiteDimensional
  | algebraMap r => exact continuous_const
  | add _ _ _ _ ih jh => exact ih.add jh
  | mul _ _ _ _ ih jh => exact ih.mul jh

private def Controlled (f : V → ℝ) :=
  Continuous f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    |f x - f y| ≤ C * gap p x y

private theorem sup_bound {f : V → ℝ} (h : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ 1 → |f x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:V) 1).exists_bound_of_continuousOn h.continuousOn
  exact ⟨|C|,abs_nonneg _,fun x hx => by
    simpa using (hC x (by simpa using hx)).trans (le_abs_self C)⟩

theorem generated_lipschitz (hp : ∀ i, p i ∈ polys V) {f : V → ℝ}
    (hf : f ∈ Algebra.adjoin ℝ (Set.range p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |f x - f y| ≤ C * gap p x y := by
  suffices h : Controlled p f from h.2
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨continuous_poly (hp i),1,by norm_num,fun x y _ _ => by
      simpa [gap] using norm_le_pi_norm (fun i => p i x - p i y) i⟩
  | algebraMap r =>
    refine ⟨continuous_const,0,le_rfl,fun x y _ _ => ?_⟩
    change |r-r| ≤ _
    simp
  | add a b _ _ ih jh =>
    obtain ⟨ha,A,hA,ha'⟩ := ih
    obtain ⟨hb,B,hB,hb'⟩ := jh
    refine ⟨ha.add hb,A+B,add_nonneg hA hB,fun x y hx hy => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ha' x y hx hy) (hb' x y hx hy))
  | mul a b _ _ ih jh =>
    obtain ⟨ha,A,hA,ha'⟩ := ih
    obtain ⟨hb,B,hB,hb'⟩ := jh
    obtain ⟨M,hM,hm⟩ := sup_bound ha
    obtain ⟨N,hN,hn⟩ := sup_bound hb
    refine ⟨ha.mul hb,M*B+N*A,by positivity,fun x y hx hy => ?_⟩
    rw [Pi.mul_apply,Pi.mul_apply,show a x*b x-a y*b y =
      a x*(b x-b y)+b y*(a x-a y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_assoc N]
    exact add_le_add (mul_le_mul (hm _ hx) (hb' x y hx hy) (abs_nonneg _) hM)
      (mul_le_mul (hn _ hy) (ha' x y hx hy) (abs_nonneg _) hN)

omit [FiniteDimensional ℝ V] in
section

def product (v x y : V) := ∏ g : G, inner ℝ v (x - ρ g y)

theorem product_diag (v x : V) : product ρ v x x = 0 := by
  unfold product
  exact prod_eq_zero (mem_univ (1:G)) (by simp)

theorem product_invariant (v x y : V) (a : G) :
    product ρ v x (ρ a y) = product ρ v x y := by
  have h : ∏ g : G, inner ℝ v (x-ρ (g*a) y) = product ρ v x y :=
    Equiv.prod_comp (Equiv.mulRight a) (fun g => inner ℝ v (x-ρ g y))
  simpa only [product,map_mul,Module.End.mul_apply] using h

private def coeff (v : V) (s : Finset G) (y : V) :=
  ∑ a : G, ∏ g ∈ s, inner ℝ v (ρ g (ρ a y))

private theorem coeff_inv (v : V) (s : Finset G) (a : G) (y : V) :
    coeff ρ v s (ρ a y) = coeff ρ v s y := by
  have h : ∑ b : G, ∏ g ∈ s, inner ℝ v (ρ g (ρ (b*a) y)) = coeff ρ v s y :=
    Equiv.sum_comp (Equiv.mulRight a) (fun b => ∏ g ∈ s, inner ℝ v (ρ g (ρ b y)))
  simpa only [coeff,map_mul,Module.End.mul_apply] using h

private theorem coeff_poly (v : V) (s : Finset G) : coeff ρ v s ∈ polys V := by
  let L := fun (a g : G) => ((innerₗ V v).comp (ρ g)).comp (ρ a)
  have h : (∑ a : G, ∏ g ∈ s, (⇑(L a g) : V → ℝ)) ∈ polys V :=
    (polys V).sum_mem (fun a _ => (polys V).prod_mem fun g _ =>
      Algebra.subset_adjoin (Set.mem_range_self (L a g)))
  convert h using 1
  funext y
  simp only [coeff,Finset.sum_apply,Finset.prod_apply]
  rfl

open scoped Classical in
private def front (v x : V) (s : Finset G) :=
  (-1:ℝ)^s.card * ∏ _g ∈ univ \ s, inner ℝ v x

private theorem expand (v x y : V) :
    (Fintype.card G:ℝ) * product ρ v x y =
      ∑ s ∈ univ.powerset, front v x s * coeff ρ v s y := by
  classical
  calc
    _ = ∑ a : G, product ρ v x (ρ a y) := by
      simp only [product_invariant,sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ a : G, ∑ s ∈ univ.powerset, front v x s *
        ∏ g ∈ s, inner ℝ v (ρ g (ρ a y)) := by
      refine sum_congr rfl (fun a _ => ?_)
      simp only [product,inner_sub_right,front]
      exact prod_sub (fun _ => inner ℝ v x) (fun g => inner ℝ v (ρ g (ρ a y))) _
    _ = _ := by rw [sum_comm]; simp only [coeff,mul_sum]

omit [Group G] in
private theorem front_bound (v x : V) (hx : ‖x‖ ≤ 1) (s : Finset G) :
    |front v x s| ≤ ‖v‖^(Fintype.card G-s.card) := by
  classical
  have h : |inner ℝ v x| ≤ ‖v‖ := by
    simpa using (norm_inner_le_norm (𝕜 := ℝ) v x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx)
  simp only [front,prod_const,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    card_sdiff_of_subset (subset_univ s),card_univ]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

end

theorem product_bound (hp : Generates ρ p) (v : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |product ρ v x y| ≤ C * gap p x y := by
  classical
  choose M hM hm using fun s =>
    generated_lipschitz p hp.1 (hp.2 _ (coeff_poly ρ v s) (coeff_inv ρ v s))
  let A := fun s : Finset G => ‖v‖^(Fintype.card G-s.card)
  let B := ∑ s ∈ univ.powerset, A s * M s
  have hb : 0 ≤ B := sum_nonneg fun s _ =>
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (hM s)
  have hg : 0 < (Fintype.card G : ℝ) := by positivity
  refine ⟨B/(Fintype.card G : ℝ),by positivity,fun x y hx hy => ?_⟩
  have he : (Fintype.card G:ℝ) * product ρ v x y =
      ∑ s ∈ univ.powerset, front v x s * (coeff ρ v s y - coeff ρ v s x) := by
    simp only [mul_sub,sum_sub_distrib,← expand,product_diag,mul_zero,sub_zero]
  rw [div_mul_eq_mul_div,le_div_iff₀ hg,mul_comm,← abs_of_pos hg,← abs_mul,he]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold B
  rw [sum_mul]
  refine sum_le_sum (fun s _ => ?_)
  rw [abs_mul,abs_sub_comm,mul_assoc]
  exact mul_le_mul (front_bound v x hx s) (hm s x y hx hy)
    (abs_nonneg _) (by unfold A;positivity)

theorem product_bound_finite (hp : Generates ρ p) (S : Finset V) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ S, ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |product ρ v x y| ≤ C * gap p x y := by
  choose M hM hm using product_bound ρ p hp
  have h : 0 ≤ ∑ v ∈ S, M v := sum_nonneg fun v _ => hM v
  refine ⟨(∑ v ∈ S, M v) + 1,by positivity,fun v hv x y hx hy => ?_⟩
  exact (hm _ x y hx hy).trans (mul_le_mul_of_nonneg_right
    ((single_le_sum (fun u _ => hM u) hv).trans (le_add_of_nonneg_right zero_le_one))
      (gap_nonneg p x y))

end OrbitMetric
end Polygon
