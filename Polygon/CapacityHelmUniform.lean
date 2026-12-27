import Polygon.CapacityHelmCore

/-! A common ball radius and a common positive interior minimum for
a converging sequence of convex bodies. Finite early indices are included. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set Capacity.Dirichlet
open scoped NNReal

variable {Q : ℕ → Body} {A R : Body} {L : ℝ≥0} {δ : ℝ}

theorem core_uniform (h : Near Q R) (ha : ∀ k, (Q k).pts ⊆ A.pts)
    {f : ℕ → Plane → ℝ} {g : Plane → ℝ}
    (hl : ∀ k, LipschitzWith L (f k))
    (hf : ∀ k p, p ∈ interior (Q k).pts → 0 < f k p)
    (hg : ∀ p ∈ interior R.pts, g p ≠ 0)
    (hc : ∀ p ∈ interior R.pts, Tendsto (fun k => f k p) atTop (𝓝 (g p))) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, Lower (Q k) δ (f k) c := by
  refine all_radii (P := fun k c => Lower (Q k) δ (f k) c)
    (fun _ _ _ _ hab hb p hp => hab.trans (hb p hp)) ?_ (core_eventual h ha hl hf hg hc hδ)
  intro k
  have hn : Near (fun _ => Q k) (Q k) := by simp [Near]
  obtain ⟨c,hc',he⟩ := core_eventual hn (fun _ => ha k) (f:=fun _ => f k) (g:=f k)
    (fun _ => hl k) (fun _ => hf k) (fun p hp => (hf k p hp).ne')
    (fun _ _ => tendsto_const_nhds) hδ
  exact ⟨c,hc',he.exists.choose_spec⟩

theorem ball_uniform (h : Near Q R) :
    ∃ b : ℝ, 0 < b ∧ ∀ k, ∃ z, closedBall z b ⊆ (Q k).pts := by
  have hi (S : Body) : ∃ b : ℝ, 0 < b ∧ ∃ z, closedBall z b ⊆ interior S.pts := by
    obtain ⟨z,hz⟩ := S.inside
    obtain ⟨b,hb,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
    exact ⟨b,hb,z,hh⟩
  refine all_radii (P:=fun k b => ∃ z, closedBall z b ⊆ (Q k).pts) ?_ ?_ ?_
  · rintro _ _ _ _ hab ⟨z,hz⟩
    exact ⟨z,(closedBall_subset_closedBall hab).trans hz⟩
  · intro k
    obtain ⟨b,hb,z,hh⟩ := hi (Q k)
    exact ⟨b,hb,z,hh.trans interior_subset⟩
  obtain ⟨b,hb,z,hh⟩ := hi R
  exact ⟨b,hb,(h.inside (isCompact_closedBall z b) hh).mono fun _ hz =>
    ⟨z,hz.trans interior_subset⟩⟩

end Polygon.Strict.Helm
