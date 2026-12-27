import Polygon.OrbitSpatialUniformAway

/-! # Both sheet neighborhoods are fixed before the choice of time slab -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Sector
namespace Slab

theorem uniform_sheets {x : Bool → Rays}
    (hu : ∀ e, Legal (x e).1) (hr : ∀ e, 0 < (x e).2.1) (hs : ∀ e, 0 < (x e).2.2)
    (ht : ∀ e, Avoids (x e) T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Bool → Set Rays, (∀ e, U e ∈ 𝓝 (x e)) ∧
      ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ → W.Rapid U := by
  choose d hd U hU h using fun e => uniform_away (hu e) (hr e) (hs e) (ht e)
  let ρ := min (d true) (d false)
  have hρ : 0 < ρ := lt_min (hd _) (hd _)
  have he (e : Bool) : ρ ≤ d e := by cases e;exact min_le_right ..;exact min_le_left ..
  refine ⟨ρ,hρ,U,hU,fun W hl hh j => ?_⟩
  have H e := h e W (by linarith [he e]) (by linarith [he e]) j
  obtain ⟨C,hC,hc⟩ := H false
  obtain ⟨B,hB,hb⟩ := H true
  refine ⟨C+B,by positivity,fun δ hd x y hv t p u => ?_⟩
  by_cases he : x ∈ Sector.cone δ ∧ y ∈ Sector.cone δ
  · rw [Sector.Test.weak_pair_split _ hd he.1 he.2]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ |p/t|^j)).trans ?_
    rw [mul_add]
    exact add_le_add (hc _ (hv false) t p u) (hb _ (hv true) t p u)
  simp only [Sector.Test.weakKernel,Sector.Test.field,id_eq,retardedPair,if_neg he,
    Complex.ofReal_zero,mul_zero,integral_zero,norm_zero]
  exact add_nonneg hC hB

end Slab


end Polygon.Transfer.NormalForm.Cone
