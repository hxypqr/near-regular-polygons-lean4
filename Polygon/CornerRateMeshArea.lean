import Polygon.CornerRateTripleMesh

/-! The mixed area is an actual limit of edge length pairings. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {X Y : Set Plane}

lemma Figure.mesh_inter (hX : Figure X) : (⋂ k, CornerRate.outer (meshSize k) X) = X := by
  refine Set.Subset.antisymm ?_ (subset_iInter fun _ =>
    path_subset_outer hX.compact hX.nonempty _)
  intro x hx
  have hs : (⋃ k, range (normal (n:=meshSize k))) ⊆ {θ | face θ x ≤ support X θ} := by
    intro t ht
    obtain ⟨k,hk⟩ := mem_iUnion.mp ht
    obtain ⟨i,rfl⟩ := hk
    exact mem_iInter.mp hx k i
  have hf : Continuous (fun θ => face θ x) := by
    simp only [face,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  have hu (θ) (hθ : θ ∈ Ico 0 (2*π)) : face θ x ≤ support X θ :=
    closure_minimal hs (isClosed_le hf (support_continuous hX.compact)) (mesh_dense hθ)
  by_contra h
  obtain ⟨L,b,hL,he⟩ := geometric_hahn_banach_closed_point hX.convex hX.compact.isClosed h
  have hn : L ≠ 0 := by
    obtain ⟨y,hy⟩ := hX.nonempty
    intro hz
    simpa [hz] using (hL y hy).trans he
  obtain ⟨θ,hθ,a,ha,hf⟩ := polar_functional L hn
  have hθ' : face θ x ≤ support X θ := by
    rcases hθ.2.eq_or_lt with hh|hh
    · rw [hh,← zero_add (2*π),Cyclic.face_periodic,support_periodic X]
      exact hu 0 ⟨le_rfl,by positivity⟩
    exact hu θ ⟨hθ.1,hh⟩
  obtain ⟨y,hy,hmax,_⟩ := support_max hX.compact hX.nonempty θ
  have hlt := (hL y hy).trans he
  rw [hf y,hf x,hmax] at hlt
  exact hlt.not_ge (mul_le_mul_of_nonneg_left hθ' ha.le)

lemma Figure.mesh_area (hX : Figure X) :
    Tendsto (fun k => areaForm (meshSize k) (support X)) atTop (𝓝 (volume.real X)) := by
  have ht := tendsto_measure_iInter_atTop (μ:=volume)
    (fun k => (shape_closed (meshSize k) (support X)).measurableSet.nullMeasurableSet)
    (mesh_decreasing X) ⟨0,shape_finite (mesh_three 0) _⟩
  have he := hX.mesh_inter
  unfold CornerRate.outer at he
  rw [he] at ht
  have hv : Tendsto (fun k => volume.real (CornerRate.outer (meshSize k) X)) atTop (𝓝 (volume.real X)) :=
    (ENNReal.tendsto_toReal hX.compact.measure_ne_top).comp ht
  exact hv.congr fun k => outer_area_formula (mesh_three k) hX.compact hX.nonempty

def pairing (n : ℕ) (X Y : Set Plane) :=
  ∑ i : Fin n, width (support X) i * support Y (normal i)

lemma area_polarize {n : ℕ} (hn : 3 ≤ n) (hX : Figure X) (hY : Figure Y) :
    areaForm n (support (X+Y)) - areaForm n (support X) - areaForm n (support Y) =
    pairing n X Y := by
  have he (θ) : support (X+Y) θ = support X θ + support Y θ := by
    simpa using support_sum hX hY zero_le_one θ
  have hw (i : Fin n) : width (support (X+Y)) i = width (support X) i + width (support Y) i := by
    simp only [width,edgeWidth,edgeOffset,he]
    ring
  have h := width_symmetric hn (support_periodic X) (support_periodic Y)
  have h' : (∑ i : Fin n, support (X+Y) (normal i) * width (support (X+Y)) i) =
      (∑ i : Fin n, support X (normal i)*width (support X) i) +
      (∑ i : Fin n, support Y (normal i)*width (support Y) i) +
      (∑ i : Fin n, support X (normal i)*width (support Y) i) +
      (∑ i : Fin n, support Y (normal i)*width (support X) i) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [he,hw]
    ring
  have hp : pairing n X Y = ∑ i : Fin n, support Y (normal i)*width (support X) i := by
    unfold pairing
    simp_rw [mul_comm (width (support X) _)]
  rw [hp,areaForm,areaForm,areaForm,h',h]
  ring

theorem pairing_limit (hX : Figure X) (hY : Figure Y) :
    Tendsto (fun k => pairing (meshSize k) X Y) atTop (𝓝 (crossArea X Y)) :=
  (((hX.add hY).mesh_area.sub hX.mesh_area).sub hY.mesh_area).congr
    fun k => area_polarize (mesh_three k) hX hY

end Polygon.CornerRate
