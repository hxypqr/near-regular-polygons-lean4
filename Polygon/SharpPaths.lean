import Polygon.SharpHull
import Polygon.SharpRadii
import Polygon.SharpVertex
import Polygon.SharpAnalytic
import Polygon.TailMarked

/-! # Two noncongruent paths with matching low-order invariant jets

The radius comparison is made about the vertex centroid in each polygon.
It is uniform over all translations, rotations and reflections. The paths
are chosen once for the order, independently of all observations. -/
noncomputable section
namespace Polygon.Sharp
open OrbitMark OrbitFactor Filter Topology
variable {n : ℕ} [NeZero n] {R : Body}

theorem approach (hn : 3 ≤ n) (hR : Regular n R) (x : space n) :
    Tendsto (fun s => gap (path hn hR x s) R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (ray_limit x).norm
  rw [norm_zero] at ht
  exact squeeze_zero' (Eventually.of_forall (fun _ => gap_nonneg _ _))
    (((ray_limit x).eventually (actual hn hR)).mono (fun _ h => h.2.2)) ht

theorem separation (hn : 3 ≤ n) (hR : Regular n R) (x y : space n)
    (hxy : ∀ i : Fin n, inner ℝ (vertex n i) (read i y) <
      inner ℝ (vertex n 0) (read 0 x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      NGon n (path hn hR x s) ∧ NGon n (path hn hR y s) ∧
      c*s ≤ gap (path hn hR x s) (path hn hR y s) := by
  obtain ⟨c,hc,hr⟩ := radii hn x y hxy
  obtain ⟨D,hD,hd⟩ := radial_bound hn
  refine ⟨c/D,div_pos hc hD,?_⟩
  filter_upwards [hr,(ray_limit x).eventually (actual hn hR),
    (ray_limit y).eventually (actual hn hR),
    (verts_limit.comp (ray_limit x)).eventually hd] with s hs hx hy he
  refine ⟨hx.1,hy.1,?_⟩
  obtain ⟨j,hj⟩ := he _ _ _ hx.1 hy.1 hx.2.1 hy.2.1 (verts_sum hn _) (verts_sum hn _) 0
  simp only [Function.comp_apply,verts,map_smul] at hj
  rw [div_mul_eq_mul_div,div_le_iff₀ hD,mul_comm _ D]
  exact le_of_add_le_add_left ((hs j).trans hj)

def Observable (hn : 3 ≤ n) (hR : Regular n R) (F : Body → ℝ) : Prop :=
  AnalyticAt ℝ (fun x => F (body hn hR x)) 0 ∧
    ∀ g, ∀ᶠ x in 𝓝 (0 : space n), F (body hn hR (action n g x)) = F (body hn hR x)

omit [NeZero n] in
private theorem pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℂ →ₗ[ℝ] E) (f : E → ℝ) (ha : AnalyticAt ℝ f 0)
    (T : E →ₗ[ℝ] E) (hh : ∀ᶠ x in 𝓝 (0:E), f (T x) = f x)
    (hn : 3 ≤ n) {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ n) (hz : ‖z‖ = 1)
    (he : ∀ a, φ (ζ*a) = T (φ a)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      |f (s • φ 1) - f (s • φ z)| ≤ b*s^n := by
  let L : ℂ →L[ℝ] E := LinearMap.toContinuousLinearMap φ
  have h : AnalyticAt ℝ (f ∘ φ) 0 :=
    AnalyticAt.comp (f:=L) (g:=f) (by rw [map_zero]; exact ha) (L.analyticAt 0)
  have ht := L.continuous.tendsto 0
  rw [map_zero] at ht
  have hr : ∀ᶠ a in 𝓝 (0:ℂ), (f ∘ φ) (ζ*a) = (f ∘ φ) a := by
    filter_upwards [ht.eventually hh] with a h'
    simp only [Function.comp_apply,he]
    exact h'
  simpa only [Function.comp_apply,map_smul] using analytic_bound hn hζ hz h hr

set_option maxHeartbeats 800000 in
theorem paths (hn : 3 ≤ n) (hR : Regular n R) :
    ∃ (P Q : ℝ → Body) (c : ℝ), 0 < c ∧
      Tendsto (fun s => gap (P s) R) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun s => gap (Q s) R) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (∀ᶠ s in 𝓝[>] (0:ℝ), NGon n (P s) ∧ NGon n (Q s) ∧ c*s ≤ gap (P s) (Q s)) ∧
      ∀ F, Observable hn hR F → ∃ b : ℝ, 0 < b ∧
        ∀ᶠ s in 𝓝[>] (0:ℝ), |F (P s) - F (Q s)| ≤ b*s^n := by
  obtain ⟨φ,ζ,z,g,hζ,hz,he,hxy⟩ := mode hn
  obtain ⟨c,hc,hs⟩ := separation hn hR _ _ hxy
  refine ⟨path hn hR (φ 1),path hn hR (φ z),c,hc,approach hn hR _,approach hn hR _,hs,?_⟩
  intro F hF
  exact pullback φ (fun x => F (body hn hR x)) hF.1 (action n g) (hF.2 g) hn hζ hz he

theorem heat_observable (hn : 3 ≤ n) (hR : Regular n R) {t : ℝ} (ht : 0 < t) :
    Observable hn hR (fun P => heat P t) := by
  constructor
  · have h := ((Tail.marked_estimates hn hR).heat t ht).div_const (c:=4*Real.pi*t)
    simpa only [Tail.full,U,mul_div_cancel_left₀ _ (by positivity : 4*Real.pi*t ≠ 0)] using h
  · intro g
    filter_upwards with x
    rw [heat,heat,eigen_congr (body_congr hn hR x g)]

end Polygon.Sharp
