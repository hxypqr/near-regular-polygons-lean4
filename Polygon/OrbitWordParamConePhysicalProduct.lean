import Polygon.OrbitWordParamConeBounded
import Polygon.OrbitWordParamConeProductError

/-! # Rapid comparison for arbitrary finite products of physical two-sheet wave kernels -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab

theorem Local.estimates (D : Local) {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ δ x y, Land D δ x y → ∀ h p T : ℝ,
      0 < h → h ≤ 1 → ε ≤ p →
      ‖(D.W.test h p T).weakKernel δ x y‖ ≤ M ∧
      ‖pairProfile D.g δ x y h p T‖ ≤ M ∧
      (ε/h)^j * ‖(D.W.test h p T).weakKernel δ x y - pairProfile D.g δ x y h p T‖ ≤ B := by
  obtain ⟨C,hC,hc⟩ := pair_bound (fun e => (D.bounded e).toFits) 0
  obtain ⟨B,hB,hb⟩ := pair_bound (fun e => (D.bounded e).toFits) j
  obtain ⟨L,hL,hl⟩ := (D.bounded false).small ε hε
  obtain ⟨R,hR,hr⟩ := (D.bounded true).small ε hε
  refine ⟨C+(L+R),B,by positivity,hB,fun δ x y hxy h p T hh hu hp => ?_⟩
  rcases hxy with ⟨hd,hx,hy,hU⟩
  have ht : ‖pairProfile D.g δ x y h p T‖ ≤ L+R :=
    (norm_sub_le _ _).trans (add_le_add (hl _ (hU false) h p T hh hu hp)
      (hr _ (hU true) h p T hh hu hp))
  have hw := hc δ hd x hx y hy hU h p T
  rw [pow_zero,one_mul] at hw
  refine ⟨(norm_le_norm_sub_add _ _).trans (add_le_add hw ht),ht.trans (le_add_of_nonneg_left hC),?_⟩
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hb δ hd x hx y hy hU h p T)
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_of_nonneg_right hp hh.le).trans (le_abs_self _)) _

variable {n m : ℕ} [NeZero n]

def physical (D : Circuit n (m+1)) (W : Fin (m+1) → Local) (δ : Arms m)
    (x y : Fin (m+1) → Plane) (f T : Arms m) (h : ℝ) : ℂ :=
  (-1:ℂ)^D.hits * ∏ i, ((W i).W.test h (f i) (T i)).weakKernel (δ i) (x i) (y i)

def packet (W : Fin (m+1) → Local) (δ : Arms m)
    (x y : Fin (m+1) → Plane) (f T : Arms m) (h : ℝ) (i : Fin (m+1)) (e : Bool) :=
  profile ((W i).g e) (physicalRays (δ i) (x i) (y i) e) h (f i) (T i)

theorem compare_product (D : Circuit n (m+1)) (W : Fin (m+1) → Local)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : Arms m) (x y : Fin (m+1) → Plane),
      (∀ i, Land (W i) (δ i) (x i) (y i)) → ∀ (f T : Arms m) (h : ℝ),
      0 < h → h ≤ 1 → (∀ i, ε ≤ f i) →
      (ε/h)^j * ‖physical D W δ x y f T h - mix D (packet W δ x y f T h)‖ ≤ C := by
  choose M B hm hb he using fun i => (W i).estimates hε j
  obtain ⟨C,hC,hc⟩ := product_error Finset.univ M B hm hb
  refine ⟨C,hC,fun δ x y hl f T h hh hu hf => ?_⟩
  have hi (i) := he i _ _ _ (hl i) h (f i) (T i) hh hu (hf i)
  rw [physical,mix_factors,←mul_sub,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact hc ((ε/h)^j) (by positivity) _ _ (fun i => (hi i).1) (fun i => (hi i).2.1)
    (fun i => (hi i).2.2)

end Slab


end Polygon.Transfer.NormalForm.Cone
