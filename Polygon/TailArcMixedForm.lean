import Polygon.TailArcMixedBase

/-! Symmetry and polarization of the area form for an arbitrary cyclic
normal fan. The width operator annihilates translations. -/

noncomputable section
namespace Polygon.CornerRate.Cyclic
open Set Real Tangential

variable {n : ℕ} {θ δ : Fin n → ℝ} (F : Cyclic θ δ)

def offsetArea (h : Fin n → ℝ) := (∑ i, h i * F.edgeLength h i) / 2

private lemma split_pair (h g : Fin n → ℝ) :
    (∑ i, h i * F.edgeLength g i) =
      ∑ i, (h (F.next i) * F.offsetLeft g (F.next i) + h i * F.offsetRight g i) := by
  simp only [edgeLength, mul_add, Finset.sum_add_distrib]
  exact congrArg (· + ∑ i, h i * F.offsetRight g i)
    (Equiv.sum_comp F.next (fun i => h i * F.offsetLeft g i)).symm

lemma edge_symmetric (h g : Fin n → ℝ) :
    (∑ i, h i * F.edgeLength g i) = ∑ i, g i * F.edgeLength h i := by
  rw [F.split_pair, F.split_pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [offsetLeft, offsetRight, Equiv.symm_apply_apply]
  ring

lemma offsetArea_sub (h g : Fin n → ℝ) (b : ℝ) :
    F.offsetArea (fun i => h i - b * g i) =
      F.offsetArea h - b * (∑ i, F.edgeLength h i * g i) + b^2 * F.offsetArea g := by
  have he : (∑ i, F.edgeLength h i * g i) = ∑ i, g i * F.edgeLength h i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he, show b * (∑ i, g i * F.edgeLength h i) =
      b/2 * (∑ i, g i * F.edgeLength h i) + b/2 * (∑ i, h i * F.edgeLength g i) by
    rw [F.edge_symmetric h g]; ring]
  unfold offsetArea
  simp only [F.edge_sub, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma offsetArea_translate (h : Fin n → ℝ) (q : Plane) :
    F.offsetArea (fun i => h i - face (θ i) q) = F.offsetArea h := by
  have he (i : Fin n) :
      F.edgeLength (fun j => h j - face (θ j) q) i = F.edgeLength h i := by
    simpa only [one_mul, F.edge_plane, sub_zero] using
      F.edge_sub h (fun j => face (θ j) q) 1 i
  unfold offsetArea
  simp only [he]
  rw [F.edge_symmetric (fun i => h i - face (θ i) q)]
  simp only [he]

lemma offsetArea_support (H : Set Plane) :
    F.offsetArea (fun i => support H (θ i)) = fanSum θ δ H := by
  rw [offsetArea, F.split_pair, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [offsetLeft, offsetRight, Equiv.symm_apply_apply, gapSample, F.ahead, gapArea]
  ring

end Polygon.CornerRate.Cyclic
