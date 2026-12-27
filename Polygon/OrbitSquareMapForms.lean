import Polygon.OrbitSquareMapWeak
import Polygon.TailTilingForms

/-! # The two variational forms on the fixed square

The pointwise formula is the cofactor expression for the inverse
metric multiplied by the true Jacobian. It applies to the common
linear graph that covers the smooth Dirichlet trials on each body.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Filter Topology Set MeasureTheory Tail.Physical Square.Domain
open scoped RealInnerProductSpace
variable {R K : Body}

def column₁ (x : Slice) (p : Plane) := diffSquare x p (frame 1 0)
def column₂ (x : Slice) (p : Plane) := diffSquare x p (frame 0 1)

lemma column_wedge (x : Slice) (p : Plane) :
    Selection.wedge (column₁ x p) (column₂ x p) = density x p := by
  simp only [column₁,column₂,diffSquare_apply,axis₁_frame,axis₂_frame,one_smul,zero_smul,
    zero_add,add_zero,density,← determinant]
  simp [Selection.wedge]
  ring

def metric (a b : Plane) (s t s' t' : ℝ) :=
  ⟪b,b⟫ * s * s' - ⟪a,b⟫ * (s*t' + t*s') + ⟪a,a⟫ * t * t'

lemma metric_eq (a b u v : Plane) :
    metric a b ⟪u,a⟫ ⟪u,b⟫ ⟪v,a⟫ ⟪v,b⟫ = Selection.wedge a b ^ 2 * ⟪u,v⟫ := by
  simp only [metric,PiLp.inner_apply,Fin.sum_univ_two,Selection.wedge,Real.inner_apply]
  ring

def pulledEnergy (x : Slice) (F G : H R) : ℝ :=
  ∫ p in R.pts, metric (column₁ x p) (column₂ x p) (dx F p) (dy F p) (dx G p) (dy G p) /
    density x p

def pulledMass (x : Slice) (F G : H R) : ℝ :=
  ∫ p in R.pts, density x p * (embed R F p * embed R G p)

private lemma energy_inner (f g : H K) :
    ⟪f,g⟫ = ∫ p in K.pts, ⟪f.val.val p,g.val.val p⟫ := by
  change ⟪f.val.val,g.val.val⟫ = _
  rw [L2.inner_def,← integral_indicator K.compact.measurableSet]
  apply integral_congr_ae
  have hz : Capacity.Dirichlet.realize K f.val ∈ Strict.H0 K := f.property
  filter_upwards [Strict.vanish_grad hz] with p hp
  by_cases h : p ∈ K.pts
  · rw [indicator_of_mem h]
  · have he : f.val.val p = 0 := hp (fun hx => h (interior_subset hx))
    rw [indicator_of_notMem h,he,inner_zero_left]

private lemma mass_inner (f g : H K) :
    ⟪embed K f,embed K g⟫ = ∫ p in K.pts, embed K f p * embed K g p := by
  rw [L2.inner_def,← integral_indicator K.compact.measurableSet]
  apply integral_congr_ae
  have hz : Capacity.Dirichlet.realize K f.val ∈ Strict.H0 K := f.property
  filter_upwards [Strict.vanish hz] with p hp
  by_cases h : p ∈ K.pts
  · rw [indicator_of_mem h]
    rw [Real.inner_apply,mul_comm]
  · have he : embed K f p = 0 := hp (fun hx => h (interior_subset hx))
    rw [indicator_of_notMem h,he,inner_zero_left]

set_option maxHeartbeats 800000 in
theorem weak_forms (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice),
      ∃ S : Submodule ℝ (H (body hn hR x) × H R),
        Covers (K:=body hn hR x) (R:=R) {f | f ∈ S} ∧
          ∀ f ∈ S, ∀ g ∈ S, ⟪f.1,g.1⟫ = pulledEnergy x f.2 g.2 ∧
            ⟪embed (body hn hR x) f.1,embed (body hn hR x) g.1⟫ = pulledMass x f.2 g.2 := by
  filter_upwards [graph_pullback hn hR,substitution hn hR,density_positive] with x hx hs hd
  obtain ⟨S,hc,hg⟩ := hx
  refine ⟨S,hc,?_⟩
  intro f hf g hgg
  constructor
  · rw [energy_inner,hs,pulledEnergy]
    apply integral_congr_ae
    filter_upwards [hg f hf,hg g hgg,ae_restrict_mem R.compact.measurableSet] with p hF hG hp
    rw [dx_frame,dy_frame,dx_frame,dy_frame,hF.2,hF.2,hG.2,hG.2]
    change _ = metric (column₁ x p) (column₂ x p) ⟪_,column₁ x p⟫ ⟪_,column₂ x p⟫
      ⟪_,column₁ x p⟫ ⟪_,column₂ x p⟫ / density x p
    rw [metric_eq,column_wedge]
    have h := hd p (reference_subset hR hp)
    field_simp
  · rw [mass_inner,hs,pulledMass]
    apply integral_congr_ae
    filter_upwards [hg f hf,hg g hgg] with p hF hG
    rw [hF.1,hG.1]

end OrbitFactor.Quad.Physical
end Polygon
