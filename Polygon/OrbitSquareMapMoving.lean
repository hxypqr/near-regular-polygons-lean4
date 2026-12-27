import Polygon.OrbitSquareMapSpectrum
import Polygon.OrbitSmoothRoots

/-! # A locally energy-bounded moving mass-orthonormal eigenfamily

Only the bounds on individual energy norms depend on the index.
The mass and equation identities hold for all indices on a single
neighborhood. No continuous choice in repeated eigenspaces is needed.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Filter Topology Tail.Physical
open scoped RealInnerProductSpace
variable {R K : Body}

lemma Pull.generalized_right {x : Slice} {P : H K ≃L[ℝ] H R}
    (h : Pull x P) {μ : ℝ} {u : H R} (hu : Generalized x μ u) (v : H R) :
    pulledEnergy x v u = μ * pulledMass x v u := by
  obtain ⟨w,rfl⟩ := P.surjective u
  obtain ⟨z,rfl⟩ := P.surjective v
  have he := hu (P z)
  rw [(h _ _).1,(h _ _).2] at he ⊢
  rw [real_inner_comm,real_inner_comm (embed K w)]
  exact he

theorem moving_mode (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∃ v : Slice → ℕ → H R,
      (∀ᶠ x in 𝓝 0, ∀ i j, pulledMass x (v x i) (v x j) = if i = j then 1 else 0) ∧
      (∀ᶠ x in 𝓝 0, ∀ i u,
        pulledEnergy x u (v x i) = Transfer.roots hn hR i x * pulledMass x u (v x i)) ∧
      ∀ i, ∃ C : ℝ, ∀ᶠ x in 𝓝 0, ‖v x i‖ ≤ C := by
  classical
  let Q := fun (x : Slice) (w : ℕ → H R) =>
    (∀ i j, pulledMass x (w i) (w j) = if i = j then 1 else 0) ∧
    (∀ i, Generalized x (Transfer.roots hn hR i x) (w i)) ∧
    ∀ i, ‖w i‖ ≤ 2 * Real.sqrt (Transfer.roots hn hR i x)
  let v := fun x => if h : ∃ w, Q x w then h.choose else 0
  have hv : ∀ᶠ x in 𝓝 (0:Slice), Q x (v x) := by
    filter_upwards [normalized_spectrum hn hR] with x hx
    have hh : ∃ w, Q x w := hx
    simp only [v,dif_pos hh]
    exact hh.choose_spec
  refine ⟨v,hv.mono (fun _ h => h.1),?_,?_⟩
  · filter_upwards [hv,full_pull hn hR] with x h hx i u
    obtain ⟨P,_,hp⟩ := hx
    exact hp.generalized_right (h.2.1 i) u
  intro i
  let r := Transfer.roots hn hR i
  have hr : Tendsto r (𝓝 0) (𝓝 (r 0)) := (Transfer.continuous_roots hn hR).self_of_nhds i
  refine ⟨2 * (Real.sqrt (r 0) + 1),?_⟩
  filter_upwards [hv,hr.sqrt.eventually (gt_mem_nhds (lt_add_one (Real.sqrt (r 0))))]
    with x h hx
  exact (h.2.2 i).trans (mul_le_mul_of_nonneg_left (le_of_lt hx) (by norm_num))

end OrbitFactor.Quad.Physical
end Polygon
