import Polygon.OrbitSquareMapClosed
import Polygon.OrbitSquareMapBounds
import Polygon.TailSmoothTransport

/-! # The square pullback on the completed Dirichlet spaces

The closed weak chain rule identifies the continuous extension of
the trial map, including its gradient and scalar representatives.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Filter Topology Set MeasureTheory Tail.Physical Square.Domain
open scoped RealInnerProductSpace
variable {R K : Body}

def ChainCore (x : Slice) (K R : Body) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
    (i : V →ₗ[ℝ] H K) (j : V →ₗ[ℝ] H R), DenseRange i ∧ DenseRange j ∧
    ∀ u, WeakChain x K R (i u,j u)

set_option maxHeartbeats 800000 in
lemma chain_core (x : Slice) (S : Submodule ℝ (H K × H R))
    (hc : Covers (K:=K) (R:=R) {f | f ∈ S})
    (hw : ∀ f ∈ S, WeakChain x K R f) : ChainCore x K R := by
  let i : S →ₗ[ℝ] H K := (LinearMap.fst ℝ (H K) (H R)).comp S.subtype
  let j : S →ₗ[ℝ] H R := (LinearMap.snd ℝ (H K) (H R)).comp S.subtype
  have hi : DenseRange i := by
    apply trials_dense
    intro u hu
    obtain ⟨v,hv⟩ := hc.1 u hu
    exact ⟨⟨(u,v),hv⟩,rfl⟩
  have hj : DenseRange j := by
    apply trials_dense
    intro v hv
    obtain ⟨u,hu⟩ := hc.2 v hv
    exact ⟨⟨(u,v),hu⟩,rfl⟩
  exact ⟨S,inferInstance,inferInstance,i,j,hi,hj,fun u => hw u.val u.property⟩

private theorem dense_relation {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [AddCommGroup V] [Module ℝ V] (i : V →ₗ[ℝ] X) (j : V →ₗ[ℝ] Y)
    (hi : DenseRange i) (hj : DenseRange j) (Q : X → Y → Prop) (hq : ∀ u, Q (i u) (j u))
    (hb : ∀ u v, Q u v → ‖v‖ ≤ 2*‖u‖ ∧ ‖u‖ ≤ 2*‖v‖)
    (hl : ∀ (f : ℕ → X) (g : ℕ → Y) u v, Tendsto f atTop (𝓝 u) →
      Tendsto g atTop (𝓝 v) → (∀ n, Q (f n) (g n)) → Q u v) :
    ∃ P : X ≃L[ℝ] Y, ∀ u, Q u (P u) := by
  have h (u : V) := hb _ _ (hq u)
  obtain ⟨P,hP⟩ := extend_dense i j hi hj 2 2 (fun u => (h u).1) (fun u => (h u).2)
  refine ⟨P,?_⟩
  intro u
  obtain ⟨f,hf,hf'⟩ := mem_closure_iff_seq_limit.mp (hi u)
  apply hl _ _ _ _ hf' ((P.continuous.tendsto u).comp hf')
  intro m
  obtain ⟨v,hv⟩ := hf m
  simp only [Function.comp_apply,← hv,hP]
  exact hq v

set_option maxHeartbeats 900000 in
lemma closed_graph_pullback (x : Slice) (hc : ChainCore x K R)
    (ht : ∀ P : Plane → Prop, (∀ᵐ p ∂volume, P p) →
      ∀ᵐ p ∂volume.restrict R.pts, P (mapSquare x p))
    (hb : ∀ f, WeakChain x K R f → ‖f.2‖ ≤ 2*‖f.1‖ ∧ ‖f.1‖ ≤ 2*‖f.2‖) :
    ∃ P : H K ≃L[ℝ] H R, ∀ u, WeakChain x K R (u,P u) := by
  obtain ⟨V,aV,mV,i,j,hi,hj,hw⟩ := hc
  exact @dense_relation (H K) (H R) V _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain K K)).toNormedSpace
    (Capacity.Dirichlet.domainComplete K K) _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R)).toNormedSpace
    (Capacity.Dirichlet.domainComplete R R) _ _ i j hi hj
    (fun u v => WeakChain x K R (u,v)) hw (fun u v h => hb (u,v) h)
    (fun _ _ _ _ hf hg h => chain_limit hf hg ht h)

theorem full_graph (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice), ∃ P : H (body hn hR x) ≃L[ℝ] H R,
      ∀ u, WeakChain x (body hn hR x) R (u,P u) := by
  filter_upwards [graph_pullback hn hR,ae_transfer hn hR,comparison hn hR] with x hx ht hb
  obtain ⟨S,hc,hw⟩ := hx
  exact closed_graph_pullback x (chain_core x S hc hw) ht hb

def Pull (x : Slice) (P : H K ≃L[ℝ] H R) : Prop :=
  ∀ u v, pulledEnergy x (P u) (P v) = ⟪u,v⟫ ∧
    pulledMass x (P u) (P v) = ⟪embed K u,embed K v⟫

set_option maxHeartbeats 900000 in
theorem full_pull (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice), ∃ P : H (body hn hR x) ≃L[ℝ] H R,
      (∀ u, WeakChain x (body hn hR x) R (u,P u)) ∧ Pull x P := by
  filter_upwards [full_graph hn hR,substitution hn hR,density_positive] with x hx hs hd
  obtain ⟨P,hP⟩ := hx
  refine ⟨P,hP,?_⟩
  intro u v
  constructor
  · symm
    rw [energy_integral,hs,pulledEnergy]
    apply integral_congr_ae
    filter_upwards [hP u,hP v,ae_restrict_mem R.compact.measurableSet] with p hF hG hp
    rw [dx_frame,dy_frame,dx_frame,dy_frame,hF.2,hF.2,hG.2,hG.2]
    change _ = metric (column₁ x p) (column₂ x p) ⟪_,column₁ x p⟫ ⟪_,column₂ x p⟫
      ⟪_,column₁ x p⟫ ⟪_,column₂ x p⟫ / density x p
    rw [metric_eq,column_wedge]
    have h := hd p (reference_subset hR hp)
    field_simp
  · symm
    rw [mass_integral,hs,pulledMass]
    apply integral_congr_ae
    filter_upwards [hP u,hP v] with p hF hG
    rw [hF.1,hG.1]

end OrbitFactor.Quad.Physical
end Polygon
