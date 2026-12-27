import Polygon.SharpMode

/-! # Uniform first-order separation of the vertex radii

Work with squared radii. After cancellation of the common constant and
division by the deformation parameter, all remaining inequalities are
strict at the reference polygon and continuous in both parameters. -/

noncomputable section
namespace Polygon.Sharp
open OrbitMark Filter Topology

variable {n : ℕ} [NeZero n]

private theorem linear_bound {x y v w : Plane} {c s : ℝ}
    (hv : ‖v‖ = ‖w‖) (hs : 0 < s)
    (h : 2 * inner ℝ v y + 2*c*‖v + s • y‖ + s * (‖y‖^2+c^2) <
      2 * inner ℝ w x + s * ‖x‖^2) :
    ‖v + s • y‖ + c*s ≤ ‖w + s • x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have e (p q : Plane) : ‖p + s • q‖^2 =
      ‖p‖^2 + 2 * (s * inner ℝ p q) + (s * ‖q‖)^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hs.le]
  nlinarith only [e v y,e w x,congrArg (fun t : ℝ => t^2) hv,mul_lt_mul_of_pos_left h hs]

theorem radii (hn : 3 ≤ n) (x y : space n)
    (hxy : ∀ i : Fin n, inner ℝ (vertex n i) (read i y) < inner ℝ (vertex n 0) (read 0 x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i : Fin n,
      ‖vertex n i + s • read i y‖ + c*s ≤ ‖vertex n 0 + s • read 0 x‖ := by
  have h : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i : Fin n,
      2 * inner ℝ (vertex n i) (read i y) + 2*c*‖vertex n i‖ <
        2 * inner ℝ (vertex n 0) (read 0 x) := by
    refine eventually_all.mpr fun i => ?_
    have t : Continuous (fun c : ℝ =>
        2 * inner ℝ (vertex n i) (read i y) + 2*c*‖vertex n i‖) := by fun_prop
    exact ((t.tendsto 0).eventually (gt_mem_nhds (by simpa using hxy i))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨c,hc,hc'⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨c,hc',eventually_all.mpr fun i => ?_⟩
  let f (s : ℝ) := 2 * inner ℝ (vertex n i) (read i y) +
    2*c*‖vertex n i + s • read i y‖ + s * (‖read i y‖^2+c^2)
  let g (s : ℝ) := 2 * inner ℝ (vertex n 0) (read 0 x) + s * ‖read 0 x‖^2
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hf₀ : f 0 - g 0 < 0 := sub_neg.mpr (by simpa [f,g] using hc i)
  have ht := ((hf.tendsto 0).sub (hg.tendsto 0)).eventually (gt_mem_nhds hf₀)
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with s hs h'
  exact linear_bound ((vertex_norm hn i).trans (vertex_norm hn 0).symm) hs (sub_neg.mp h')

end Polygon.Sharp
