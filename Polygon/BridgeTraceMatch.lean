import Polygon.BridgeSurvivalIsometry
import Polygon.BridgeSpectralFiber
import Polygon.CapacityCanonicalFold
import Polygon.Simplicity

/-! # Boundary quotients and matching of entire clusters

Quotients are formed with the real pointwise representatives fixed by the
heat semigroup. The traces, whenever they exist from the full interior,
are continuous. Equality of the diagonal projectors is sufficient for
orthogonal matching, even for a multiple eigenvalue. -/
noncomputable section
namespace Polygon.SideKernel
open Filter Set Topology Metric Capacity Clusters CornerRate.Kernel

variable {R : Body} {g : ℕ → Boundary R → ℝ}

def Traces (R : Body) (g : ℕ → Boundary R → ℝ) : Prop :=
  ∀ j (p : Boundary R), Tendsto
    (fun x => pointMode R j x / pointMode R 0 x)
    (𝓝[interior R.pts] p.val) (𝓝 (g j p))

lemma boundary_ne (p : Boundary R) : (𝓝[interior R.pts] p.val).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,
    R.convex.closure_interior_eq_closure_of_nonempty_interior R.inside]
  exact p.property.1

theorem Traces.cont (h : Traces R g) (j : ℕ) : Continuous (g j) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  obtain ⟨δ,hδ,hp⟩ := Metric.tendsto_nhdsWithin_nhds.mp (h j p) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro q hq
  haveI := boundary_ne q
  have hu : ∀ᶠ x in 𝓝[interior R.pts] q.val, dist x p.val < δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (show q.val ∈ ball p.val δ from hq))
  obtain ⟨x,hx,hq',hp'⟩ := ((eventually_mem_nhdsWithin).and
    ((Metric.tendsto_nhds.mp (h j q) (ε/2) (half_pos hε)).and hu)).exists
  exact (dist_triangle_left _ _ _).trans_lt
    ((add_lt_add hq' (hp hx hp')).trans_eq (add_halves ε))

lemma ground_square {Q : Plane ≃ₗᵢ[ℝ] Plane} (hQ : Invariant R Q) (x : Plane) :
    (pointMode R 0 x)^2 = (pointMode R 0 (Q x))^2 := by
  let Λ : Set.range (eigen R) := ⟨_,mem_range_self 0⟩
  have hi (j : ℕ) : j ∈ ({0} : Finset ℕ) ↔ eigen R j = Λ.val := by
    rw [Finset.mem_singleton]
    refine ⟨fun h => by subst j; rfl,fun e => ?_⟩
    by_contra hj
    exact ((first_gap R).trans_le (eigen_ordered R (Nat.one_le_iff_ne_zero.mpr hj))).ne e.symm
  simpa using pointMode_fiber (fun t _ => hQ.2 t x) Λ {0} hi

lemma norm_vector (I : Finset ℕ) (p : Boundary R) :
    ‖vector I g p‖^2 = ∑ j ∈ I, (g j p)^2 := by
  rw [EuclideanSpace.norm_sq_eq,← I.sum_attach]
  simp [Capacity.vector,sq_abs]

lemma Traces.matching (h : Traces R g) {Q : Plane ≃ₗᵢ[ℝ] Plane}
    (hQ : Invariant R Q) {p q : Boundary R} (he : Q p.val = q.val) : Side.Match g p q := by
  intro Λ I hI
  have ht : Tendsto Q (𝓝[interior R.pts] p.val) (𝓝[interior R.pts] q.val) := by
    rw [← he,tendsto_nhdsWithin_iff]
    exact ⟨Q.continuous.continuousWithinAt,eventually_mem_nhdsWithin.mono fun _ hx => hQ.1 hx⟩
  let a (x : Plane) := ∑ j ∈ I, (pointMode R j x/pointMode R 0 x)^2
  have ha (z : Boundary R) : Tendsto a (𝓝[interior R.pts] z.val) (𝓝 (‖vector I g z‖^2)) := by
    rw [norm_vector]
    exact tendsto_finsetSum I fun j _ => (h j z).pow 2
  have hb (x : Plane) : a (Q x) = a x := by
    simp only [a,div_pow,← Finset.sum_div,← ground_square hQ x,
      ← pointMode_fiber (fun t _ => hQ.2 t x) Λ I hI]
  haveI := boundary_ne p
  have heq := tendsto_nhds_unique (ha p) (((ha q).comp ht).congr fun x => hb x)
  have hn := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
  exact ⟨_,(Submodule.reflection_sub hn).symm⟩

end Polygon.SideKernel
