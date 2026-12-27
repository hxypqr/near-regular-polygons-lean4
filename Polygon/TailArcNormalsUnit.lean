import Polygon.TailArcNormals
import Polygon.Contact

/-! Vector form of the analytic normal lift and its supporting property. -/
noncomputable section
namespace Polygon.Tail.Fan
open Set Filter Topology Real CornerRate Tangential OrbitMark OrbitFactor
open scoped ContDiff
variable {n : ℕ} [NeZero n] {R : Body}

open scoped RealInnerProductSpace

def unitNormal (p : space n) (i : Fin n) := Tangential.ray 1 (theta p i)

lemma unitNormal_norm (p : space n) (i : Fin n) : ‖unitNormal p i‖ = 1 :=
  ray_norm zero_le_one _

lemma unitNormal_continuous (hn : 3 ≤ n) (i : Fin n) :
    ContinuousAt (fun p : space n => unitNormal p i) 0 := by
  have h := theta_continuous hn i
  have hc : Continuous (fun a : ℝ => Tangential.ray 1 a) := by
    have h' : Continuous (fun a : ℝ => ![1 * cos a, 1 * sin a]) := by
      apply continuous_pi
      intro j
      fin_cases j <;> simp <;> fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h'
  exact hc.continuousAt.comp h

variable {K : Body} {p : space n}
lemma NormalData.outward (h : NormalData K p) (i : Fin n) :
    ‖unitNormal p i‖ = 1 ∧ ⟪unitNormal p i, chord p i⟫ = 0 ∧
      ∀ x ∈ K.pts, ⟪unitNormal p i, x⟫ ≤ ⟪unitNormal p i, displaced p i⟫ := by
  refine ⟨unitNormal_norm _ _, ?_, ?_⟩
  · rw [unitNormal, Contact.ray_inner, chord, map_sub, (h.ends i).1, (h.ends i).2, sub_self]
  intro x hx
  rw [unitNormal, Contact.ray_inner, Contact.ray_inner, (h.ends i).1]
  exact (support_max K.compact K.nonempty (theta p i)).choose_spec.2.2 x hx

end Polygon.Tail.Fan

