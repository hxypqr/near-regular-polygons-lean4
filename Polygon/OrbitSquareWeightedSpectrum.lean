import Polygon.OrbitSquareWeightRows
import Polygon.OrbitSquareMapMoving

/-! # The two moving modes along a weighted marking of the square

The upper eigenvalue is listed first. Both modes come from one
mass-orthonormal family, including where the two values coincide.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Weighted
open Square Physical Tail.Physical Filter Topology
variable {R : Body} {m n : ℕ}

def levelPair (hR : Regular 4 R) (hs : Selected m n) (x : Params) (t : ℝ) : Fin 2 → ℝ :=
  ![Transfer.roots (by decide) hR (Square.start hR hs+1) (paths x t),
    Transfer.roots (by decide) hR (Square.start hR hs) (paths x t)]

lemma levelPair_split (hR : Regular 4 R) (hs : Selected m n) (x : Params) (t : ℝ) :
    Transfer.splitting (by decide) hR (Square.start hR hs) (paths x t) =
      ((levelPair hR hs x t 0 - levelPair hR hs x t 1) / 2)^2 := rfl

lemma levelPair_tendsto (hR : Regular 4 R) (hs : Selected m n) (x : Params) (i : Fin 2) :
    Tendsto (fun t => levelPair hR hs x t i) (𝓝[≠] (0:ℝ)) (𝓝 (Frequency m n)) := by
  have ht : Tendsto (paths x) (𝓝[≠] 0) (𝓝 0) :=
    (curve_tendsto x).mono_left nhdsWithin_le_nhds
  have he (j : ℕ) : Tendsto (fun t => Transfer.roots (by decide) hR j (paths x t))
      (𝓝[≠] 0) (𝓝 (eigen R j)) := by
    rw [← Transfer.roots_origin (by decide) hR j]
    exact ((Transfer.continuous_roots (by decide) hR).self_of_nhds j).tendsto.comp ht
  rw [← Square.start_eigen hR hs]
  fin_cases i
  · rw [← (Square.start_doublet hR hs _).mpr (Or.inr rfl)]
    exact he (Square.start hR hs+1)
  · exact he (Square.start hR hs)

theorem pair_spectrum (hR : Regular 4 R) (hs : Selected m n) (x : Params) :
    ∃ (v : ℝ → Fin 2 → H R) (B : ℝ),
      (∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ‖v t i‖ ≤ B) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i j,
        pulledMass (paths x t) (v t i) (v t j) = if i=j then 1 else 0) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i u,
        pulledEnergy (paths x t) u (v t i) = levelPair hR hs x t i *
          pulledMass (paths x t) u (v t i)) ∧
      ∀ i, Tendsto (fun t => levelPair hR hs x t i) (𝓝[≠] 0) (𝓝 (Frequency m n)) := by
  obtain ⟨v,hm,he,hb⟩ := moving_mode (by decide) hR
  let k : Fin 2 → ℕ := ![Square.start hR hs+1,Square.start hR hs]
  have hk : Function.Injective k := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [k]
  obtain ⟨B₀,h₀⟩ := hb (k 0)
  obtain ⟨B₁,h₁⟩ := hb (k 1)
  have ht : Tendsto (paths x) (𝓝[≠] 0) (𝓝 0) :=
    (curve_tendsto x).mono_left nhdsWithin_le_nhds
  refine ⟨fun t i => v (paths x t) (k i), max B₀ B₁,?_,?_,?_,levelPair_tendsto hR hs x⟩
  · filter_upwards [ht.eventually h₀,ht.eventually h₁] with t h h' i
    fin_cases i
    · exact h.trans (le_max_left _ _)
    · exact h'.trans (le_max_right _ _)
  · filter_upwards [ht.eventually hm] with t h i j
    simp only [h,hk.eq_iff]
  · filter_upwards [ht.eventually he] with t h i u
    fin_cases i
    · exact h (k 0) u
    · exact h (k 1) u

end OrbitFactor.Quad.Weighted
end Polygon
