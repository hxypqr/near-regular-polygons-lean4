import Polygon.TailRealChange
import Polygon.TailDense

/-! # Passing both identities from a common core to the energy completions -/
noncomputable section
namespace Polygon.Tail.Physical
open OrbitMark OrbitFactor Filter Topology
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n] {R K : Body}

lemma norm_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |a^2-b^2| ≤ 1/2 * b^2) : b ≤ 2*a ∧ a ≤ 2*b := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor
  · by_contra! h'
    nlinarith [sq_nonneg b,mul_lt_mul_of_pos_right h' (by linarith : 0 < b+2*a)]
  · by_contra! h'
    nlinarith [sq_nonneg b,mul_lt_mul_of_pos_right h' (by linarith : 0 < a+2*b)]

def Core (p : space n) (R K : Body) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
    (i : V →ₗ[ℝ] H K) (j : V →ₗ[ℝ] H R), DenseRange i ∧ DenseRange j ∧
    ∀ u v, energy p (j u) (j v) = ⟪i v,i u⟫_ℝ ∧
      mass p (embed R (j u)) (embed R (j v)) =
        ⟪embed K (i v),embed K (i u)⟫_ℝ

set_option maxHeartbeats 1000000 in
lemma core_change (p : space n) (hc : Core p R K)
    (he : ∀ u : H R, |energy p u u - ‖u‖^2| ≤ (1/2)*‖u‖^2) :
    ∃ P : H K ≃L[ℝ] H R, ∀ u v,
      energy p (P u) (P v) = ⟪v,u⟫_ℝ ∧
      mass p (embed R (P u)) (embed R (P v)) = ⟪embed K v,embed K u⟫_ℝ := by
  obtain ⟨V,aV,mV,i,j,hi,hj,h⟩ := hc
  have hn (u : V) : ‖j u‖ ≤ 2*‖i u‖ ∧ ‖i u‖ ≤ 2*‖j u‖ := by
    apply norm_pair (norm_nonneg _) (norm_nonneg _)
    have h₁ := he (j u)
    rw [(h u u).1,real_inner_self_eq_norm_sq] at h₁
    exact h₁
  obtain ⟨P,hP⟩ := @extend_dense (H K) (H R) V _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain K K)).toNormedSpace
    (Capacity.Dirichlet.domainComplete K K) _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R)).toNormedSpace
    (Capacity.Dirichlet.domainComplete R R) _ _ i j hi hj 2 2 (fun u => (hn u).1) (fun u => (hn u).2)
  refine ⟨P,?_⟩
  intro u v
  refine hi.induction_on₂ (p := fun u v => energy p (P u) (P v) = ⟪v,u⟫_ℝ ∧
    mass p (embed R (P u)) (embed R (P v)) = ⟪embed K v,embed K u⟫_ℝ) ?_ ?_ u v
  · change IsClosed ({q : H K × H K | energy p (P q.1) (P q.2) = ⟪q.2,q.1⟫_ℝ} ∩
      {q : H K × H K | mass p (embed R (P q.1)) (embed R (P q.2)) =
        ⟪embed K q.2,embed K q.1⟫_ℝ})
    apply IsClosed.inter
    · apply isClosed_eq _ (by fun_prop)
      unfold energy increment
      fun_prop
    · apply isClosed_eq _ (by fun_prop)
      unfold mass
      fun_prop
  · intro u v
    rw [hP,hP]
    exact h u v

end Polygon.Tail.Physical
