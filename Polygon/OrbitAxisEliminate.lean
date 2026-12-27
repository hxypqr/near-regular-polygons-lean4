import Polygon.OrbitAxisPrefix
import Polygon.OrbitAxisPivot

/-! # Exact determinant of the physical transverse Hessian at common frequency

Each direct link contributes a signed jump, while a corner contributes
two independent radial terms. The two added endpoint terms cancel in
the cyclic sum. The surviving length factors are the true tip-to-tip
lengths of the plan, even when an arm contains many direct links. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

namespace Axis

private lemma zero_weight (ρ : ℝ) {g : ℝ} (hg : 0 < g) : wt ρ g 0 = ρ/g := by
  rw [wt,zero_pow (by decide : 2 ≠ 0),add_zero,sqrt_sq hg.le,←two_mul]
  field_simp

private lemma split_direct (ρ x y X Y : ℝ) {a t b : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hb : b^2 = 1) :
    ρ/t * (b*x-X) * (b*y-Y) + ρ/a*X*Y - ρ/(a+t)*x*y =
      ρ * ((a+t)/a) * (1/t) * (X-b*a/(a+t)*x) * (Y-b*a/(a+t)*y) := by
  rcases sq_eq_one_iff.mp hb with rfl|rfl <;> field_simp <;> ring

private lemma split_corner (ρ x y X Y : ℝ) {a t u : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hu : 0 < u) :
    ρ/t*X*Y + ρ/u*x*y + ρ/a*X*Y - ρ/u*x*y =
      ρ * (u/a) * ((a+t)/(t*u)) * X * Y := by
  field_simp
  ring

end Axis

def gaps (G : CornerPlan e T X) (u : Samples k) (i : Fin (k+1)) :=
  if i ∈ G.cuts then beforeGap e X u i * afterGap e X u i else straightGap T u i

lemma Spaced.gaps_pos (h : G.Spaced u) (i : Fin (k+1)) : 0 < G.gaps u i := by
  unfold gaps
  split
  next hi => exact mul_pos ((h i).1 hi).1 ((h i).1 hi).2
  next hi => exact (h i).2 hi

namespace Prefix
variable (A : G.Prefix u)
open Axis

def ratio (b : Samples k) (i : Fin (k+1)) :=
  if i ∈ G.cuts then 0 else b i * A.a (previous i) / A.a i

def spanLength (i : Fin (k+1)) :=
  if i ∈ G.cuts then A.a (previous i) + beforeGap e X u i else 1

def diagonal (ρ : ℝ) (i : Fin (k+1)) :=
  ρ * (A.a i / A.a (previous i)) * (A.spanLength i / G.gaps u i)

theorem split (hu : G.Spaced u) (hb : ∀ i, b i ^ 2 = 1) (ρ : ℝ)
    (x y : Samples k) (i : Fin (k+1)) :
    G.edgeForm b ((u,fun _ => ρ),0) x y i +
      ρ / A.a (previous i) * x (previous i) * y (previous i) - ρ / A.a i * x i * y i =
      A.diagonal ρ i * Axis.residual (A.ratio b) x i * Axis.residual (A.ratio b) y i := by
  simp only [edgeForm,Pi.zero_apply,diagonal,spanLength,gaps,Axis.residual,ratio]
  by_cases hi : i ∈ G.cuts
  · obtain ⟨ht,hv⟩ := (hu i).1 hi
    simp only [if_pos hi,zero_weight ρ ht,zero_weight ρ hv,A.reset i hi,zero_mul,sub_zero]
    exact split_corner _ _ _ _ _ (A.pos _) ht hv
  have ht := (hu i).2 hi
  simp only [if_neg hi,jump,Pi.zero_apply,mul_zero,sub_zero,zero_weight ρ ht,A.step i hi]
  exact split_direct _ _ _ _ _ (A.pos _) ht (hb i)

theorem polar (hu : G.Spaced u) (hb : ∀ i, b i ^ 2 = 1) (ρ : ℝ) (x y : Samples k) :
    G.graphForm b ((u,fun _ => ρ),0) x y =
      ∑ i, A.diagonal ρ i * Axis.residual (A.ratio b) x i * Axis.residual (A.ratio b) y i := by
  have he : ∑ i, ρ / A.a (previous i) * x (previous i) * y (previous i) =
      ∑ i, ρ / A.a i * x i * y i := by
    simp only [previous_sub,sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-1:Fin (k+1))) (fun i => ρ / A.a i * x i * y i)
  simp_rw [← A.split hu hb ρ x y]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,he,add_sub_cancel_right]
  rfl

variable {r : ℕ} [NeZero r]

theorem prod_diagonal (hc : G.cuts.card = r) (ρ : ℝ) :
    ∏ i, A.diagonal ρ i = ρ^(k+1) * ((∏ i, length hc i) / ∏ i, G.gaps u i) := by
  have h₁ : ∏ i, A.a (previous i) = ∏ i, A.a i := by
    simp only [previous_sub,sub_eq_add_neg]
    exact Equiv.prod_comp (Equiv.addRight (-1:Fin (k+1))) A.a
  have h₂ : ∏ i, A.spanLength i = ∏ i, length hc i := by
    simp only [spanLength,←Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact A.prod_legs hc
  have ha := (Finset.prod_pos (s:=Finset.univ) (fun i _ => A.pos i)).ne'
  unfold diagonal
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_div_distrib,
    Finset.prod_div_distrib,h₁,h₂,div_self ha,mul_one,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]

end Prefix

theorem Spaced.gram_det {r : ℕ} [NeZero r] (hu : G.Spaced u) (hc : G.cuts.card = r)
    (hb : ∀ i, b i ^ 2 = 1) (ρ : ℝ) :
    (Gram.matrix (G.graphForm b) ((u,fun _ => ρ),0)).det =
      ρ^(k+1) * ((∏ i, length hc i) / ∏ i, G.gaps u i) := by
  have hm := marked hc 0
  obtain ⟨A⟩ := hu.prefix ⟨_,hm⟩
  have hz : A.ratio b (atSlot hc 0) = 0 := if_pos hm
  rw [← A.prod_diagonal hc ρ]
  exact Axis.determinant _ _ hz (fun i j => A.polar hu hb ρ _ _)

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
