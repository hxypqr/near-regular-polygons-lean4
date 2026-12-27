import Polygon.CapacityNearError
import Polygon.CapacityInteriorModes

/-! A fixed-point limit of the modes and ordinary quotient gradients
in the moving interiors determine all ambient Lipschitz ratios. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet.InteriorModes
open Filter Set MeasureTheory
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K} (M : InteriorModes F)

lemma extension (j : ℕ) :
    ∃ (C : ℝ≥0) (f : Plane → ℝ) (ε : ℕ → ℝ), LipschitzWith C f ∧
      (∀ x ∈ interior R.pts, f x = M.v j x / M.v 0 x) ∧
      (∀ i, 0 ≤ ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i, ∀ x ∈ interior (F.outer i).pts, dist (M.ratio i j x) (f x) ≤ ε i := by
  obtain ⟨C,hC⟩ := M.uniform j
  have hh : LipschitzOnWith C (fun x => M.v j x / M.v 0 x) (interior R.pts) :=
    F.near_outer.limit_lip (hC.mono fun i hi => (M.lip i j).weaken hi) (M.pointwise j)
  obtain ⟨u,hu,he⟩ := hh.extend_real
  have ht (x) (hx : x ∈ interior R.pts) :
      Tendsto (fun i => M.ratio i j x) atTop (𝓝 (u x)) := by
    rw [← he hx]
    exact M.pointwise j x hx
  obtain ⟨f,ε,hf,he',hd⟩ := F.near_outer.control_error (fun i => M.lip i j) hC
    hu.continuous.continuousOn ht
  exact ⟨C,f,ε,hf,fun x hx => (he' (interior_subset hx)).trans (he hx).symm,hd⟩

variable [CompactSpace A.pts]

theorem ratios (D : Factory A) :
    ∃ f : ℕ → C(A.pts,ℝ), Nonempty (Ratios F D f) ∧
      ∀ j, ∀ x ∈ interior R.pts, f j (D.e x) = M.v j x / M.v 0 x := by
  choose C u ε hl he hn ht hb using M.extension
  let f := fun j => (⟨fun p => u j p,(hl j).continuous.comp continuous_subtype_val⟩ : C(A.pts,ℝ))
  let s : ℕ → Set A.pts := fun i => Subtype.val ⁻¹' interior (F.outer i).pts
  let g := fun i j (x : A.pts) => M.ratio i j x
  refine ⟨f,restricted_ratios F D f s g M.bound C (fun i j => ε j i)
    (fun j x y => hl j x.val y.val) ?_ ?_ (fun i j => hn j i) ht ?_ ?_ (M.mode D),?_⟩
  · exact fun i j x hx y hy => M.lip i j (show x.val ∈ interior (F.outer i).pts from hx)
      (show y.val ∈ interior (F.outer i).pts from hy)
  · intro j
    obtain ⟨L,hL⟩ := M.uniform j
    exact ⟨L,hL.mono fun i hi => NNReal.coe_le_coe.mpr hi⟩
  · exact fun i j x hx => hb j i x.val hx
  · intro i
    filter_upwards [outer_vanish F i 0] with p hp hh
    apply hp
    intro hj
    have ha := (F.q i).inside (interior_subset hj)
    apply hh
    rw [show D.e p = ⟨p,ha⟩ from D.fixed ⟨p,ha⟩]
    exact hj
  intro j x hx
  have ha := F.container (interior_subset hx)
  rw [show D.e x = ⟨x,ha⟩ from D.fixed ⟨x,ha⟩]
  exact he j x hx

end Polygon.Capacity.Dirichlet.InteriorModes
