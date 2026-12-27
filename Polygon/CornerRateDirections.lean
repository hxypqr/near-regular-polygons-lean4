import Polygon.CornerRateExternal

/-! Representation by all directions, and reduction from a compact
path to its closed convex hull. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {H : Set Plane} {K : Body}

lemma polar_functional (L : Plane →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ θ ∈ Icc (0:ℝ) (2*π), ∃ a : ℝ, 0 < a ∧ ∀ x, L x = a*face θ x := by
  let u : Plane := !₂[1,0]
  let v : Plane := !₂[0,1]
  let z : ℂ := ⟨L u,L v⟩
  have he (x : Plane) : L x = z.re * x 0 + z.im * x 1 := by
    have hex : x 0 • u + x 1 • v = x := by
      ext i
      fin_cases i <;> simp [u,v]
    have h := congrArg L hex
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    change L x = L u * x 0 + L v * x 1
    linarith only [h]
  have hz : z ≠ 0 := by
    intro h
    apply hL
    ext x
    simp [he x,h]
  let θ := if 0 ≤ z.arg then z.arg else z.arg + 2*π
  have hθ : θ ∈ Icc 0 (2*π) := by
    have hu := Complex.arg_le_pi z
    have hl := Complex.neg_pi_lt_arg z
    unfold θ
    split <;> constructor <;> linarith [pi_pos]
  refine ⟨θ,hθ,‖z‖,norm_pos_iff.mpr hz,?_⟩
  intro x
  have hf : face θ = face z.arg := by unfold θ; split; rfl; exact Cyclic.face_periodic _
  rw [hf,he x]
  change _ = ‖z‖*(cos z.arg * x 0 + sin z.arg * x 1)
  rw [Complex.cos_arg hz,Complex.sin_arg]
  field_simp

theorem described (K : Body) : Described K := by
  refine Set.Subset.antisymm ?_ ((figure_body K).inside_outer _)
  intro x hx
  by_contra h
  obtain ⟨L,b,hL,he⟩ := geometric_hahn_banach_closed_point K.convex K.compact.isClosed h
  have hn : L ≠ 0 := by
    obtain ⟨y,hy⟩ := K.nonempty
    intro hz
    simpa [hz] using (hL y hy).trans he
  obtain ⟨θ,hθ,a,ha,hf⟩ := polar_functional L hn
  obtain ⟨y,hy,hmax,_⟩ := support_max K.compact K.nonempty θ
  have hlt := (hL y hy).trans he
  rw [hf y,hf x,hmax] at hlt
  exact hlt.not_ge (mul_le_mul_of_nonneg_left (hx θ hθ) ha.le)

def filled (H : Set Plane) := closure (convexHull ℝ H)

lemma subset_filled (H : Set Plane) : H ⊆ filled H :=
  (subset_convexHull ℝ H).trans subset_closure

lemma filled_figure (hc : IsCompact H) (h0 : 0 ∈ H) : Figure (filled H) := by
  have hsub := convexHull_min (boxRadius_contains hc) (convex_closedBall _ _)
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall),(convex_convexHull ℝ H).closure,
      ⟨_,subset_filled H h0⟩⟩

lemma filled_support (hc : IsCompact H) (h0 : 0 ∈ H) :
    support (filled H) = support H := by
  funext θ
  obtain ⟨x,hx,he,hu⟩ := support_max hc ⟨_,h0⟩ θ
  have hs : H ⊆ {y | face θ y ≤ support H θ} := fun _ h => hu _ h
  have hsub := convexHull_min hs (convex_halfSpace_le (face θ).isLinear _)
  have hcl := closure_minimal hsub
    (isClosed_le (face θ).continuous_of_finiteDimensional continuous_const)
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,subset_filled H hx,he⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hcl hy

lemma filled_erode (K : Body) (H : Set Plane) (s : ℝ) :
    erode K.pts s (filled H) = erode K.pts s H := by
  rw [hull K.convex s H]
  ext x
  constructor
  · exact fun h y hy => h y (subset_closure hy)
  intro h y hy
  have hs : convexHull ℝ H ⊆ (fun z => x+s • z) ⁻¹' K.pts := h
  exact closure_minimal hs (K.compact.isClosed.preimage (by fun_prop)) hy

end Polygon.CornerRate
