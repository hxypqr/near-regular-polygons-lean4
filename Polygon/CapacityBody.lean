import Polygon.CapacityLocalization
import Polygon.CapacityGap
import Polygon.CutResponse
import Polygon.Index
import Polygon.Strip

/-! Specializing the nested Hilbert spaces to variational eigenvalues of
convex bodies in a polygonal atlas. -/
noncomputable section
namespace Polygon.Capacity
open Clusters MeasureTheory Filter
open scoped Topology

theorem eigen_pos (K : Body) (j : ℕ) : 0 < eigen K j := by
  let v : Plane := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  obtain ⟨M,hM⟩ := K.compact.exists_bound_of_continuousOn
    (f := fun y => inner ℝ v (y - (0 : Plane))) (by fun_prop)
  have hr : 0 < |M| + 1 := by positivity
  have hs := strip K 0 v _ hr hv (fun y hy => by
    rw [← Real.norm_eq_abs]
    exact (hM y hy).trans ((le_abs_self _).trans (lt_add_one _).le))
  exact lt_of_lt_of_le ((div_pos one_pos (by positivity : 0 < 4*(|M|+1)^2)).trans_le
    ((div_le_iff₀' (by positivity)).mpr hs)) (eigen_ordered K (Nat.zero_le j))

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Atlas n R E} {g : ℕ → Boundary R → ℝ} {A : Measure (Boundary R) → Prop}

/-- Remaining analytic inputs on a subsequence of cuts. The spaces H,V
can be taken on any common disk containing the aligned bodies, Ω is the
ambient measure space, and T is a class of smooth multipliers. -/
def Inputs (D : Atlas n R E) (g : ℕ → Boundary R → ℝ)
    (A : Measure (Boundary R) → Prop) : Prop :=
  ∀ K : ℕ → Body, Approaches K R → (∀ i, 0 < loss D.Q (K i)) →
    ∃ (φ : ℕ → ℕ) (μ : Measure (Boundary R)), StrictMono φ ∧ IsProbabilityMeasure μ ∧ A μ ∧
      ∃ (H V Ω T : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : MeasurableSpace Ω)
        (P : ∀ i, Pair H V (eigen (D.Q (K (φ i)))) (eigen (K (φ i))))
        (C : CompactInput P), Nonempty (Localization C g μ Ω T)

theorem spectra {K : ℕ → Body} (D : Atlas n R E) (hK : Approaches K R)
    (hcont : ∀ {P : ℕ → Body} {K}, Approaches P K →
      ∀ j, Tendsto (fun i => eigen (P i) j) atTop (𝓝 (eigen K j))) :
    Spectra (fun i => eigen (D.Q (K i))) (fun i => eigen (K i)) (eigen R) where
  xpos := fun _ => eigen_pos _
  ypos := fun _ => eigen_pos _
  zpos := eigen_pos R
  nested := fun i j => eigen_mono (D.encloses (K i)) j (Trials.exists_admissible _ _)
  ymono := fun i => eigen_ordered (K i)
  zmono := eigen_ordered _
  xlim := hcont (D.close hK)
  ylim := hcont hK

end Polygon.Capacity
