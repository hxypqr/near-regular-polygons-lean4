import Polygon.CapacityFrame

/-! Interior normal segments in the canonical side chart. -/
noncomputable section
namespace Polygon.Capacity.Side
open Metric Set Tangential Real
open scoped RealInnerProductSpace

lemma normal_interior {R : Body} {a : ℝ} {u : Plane}
    (ha : 0 < a) (h0 : (0:Plane) ∈ interior R.pts)
    (hs : ∀ z : ℝ, |z| ≤ edge → a • u + z • turn u ∈ R.pts)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Ioo (0:ℝ) d, frame (a • u) u (x,y) ∈ interior R.pts := by
  have hz := dist_edge_lt hx
  rw [Real.dist_eq] at hz
  have hdz : 0 < 1-2*|x-edge| := by unfold edge at *; linarith
  refine ⟨a*(1-2*|x-edge|),mul_pos ha hdz,?_⟩
  intro y hy
  let t := y/a
  have ht : 0 < t := div_pos hy.1 ha
  have ht' : t < 1-2*|x-edge| := (div_lt_iff₀' ha).mpr hy.2
  have ht₁ : 0 < 1-t := by linarith [abs_nonneg (x-edge)]
  have hbound : |(x-edge)/(1-t)| ≤ edge := by
    rw [abs_div,abs_of_pos ht₁,div_le_iff₀ ht₁]
    unfold edge at *
    linarith
  have h := R.convex.combo_interior_self_mem_interior h0 (hs _ hbound) ht ht₁.le
    (by ring : t+(1-t)=1)
  rw [smul_zero,zero_add,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht₁.ne',
    sub_mul,one_mul,show t*a = y from div_mul_cancel₀ _ ha.ne'] at h
  rw [frame]
  dsimp
  rw [sub_smul] at h
  rwa [sub_add_eq_add_sub] at h

lemma endpoints {a d : ℝ} (hd : sin d ≠ 0) :
    let r := (2*sin d)⁻¹
    let v := ray 1 a
    (r*cos d) • v + (-edge) • turn v = ray r (a-d) ∧
    (r*cos d) • v + edge • turn v = ray r (a+d) := by
  have hs : (2*sin d)⁻¹ * sin d = edge := by
    unfold edge
    field_simp
  dsimp only
  constructor <;> ext j <;> fin_cases j <;>
    simp [ray,turn,cos_sub,sin_sub,cos_add,sin_add,← hs] <;> ring

lemma regular_span {R : Body} {n : ℕ} (hn : 3 ≤ n) (hR : Regular n R)
    (i : Fin n) (z : ℝ) (hz : |z| ≤ edge) :
    apothem n • Contact.normal n i + z • turn (Contact.normal n i) ∈ R.pts := by
  obtain ⟨_,hπ,hr,_⟩ := geom hn
  have hs : sin (π/n) ≠ 0 := by
    intro h
    rw [h,mul_zero,inv_zero] at hr
    exact lt_irrefl _ hr
  let r := (2*sin (π/n))⁻¹
  let t := (i.val:ℝ) * (2*π/n)
  have hvertex (j : Fin n) : ray r (j.val*(2*π/n)) ∈ R.pts := by
    rw [← vertex_expr,hR.2]
    exact subset_convexHull ℝ _ (mem_range_self _)
  have h₁ := hvertex i
  obtain ⟨j,hj⟩ := next_ray (r := r) hπ i
  have h₂ : ray r (t+π/n+π/n) ∈ R.pts := by
    rw [show t+π/n+π/n = i.val*(2*(π/n))+2*(π/n) by unfold t; ring,hj,
      show 2*(π/n) = 2*π/n by ring]
    exact hvertex j
  obtain ⟨h₃,h₄⟩ := endpoints (a := t+π/n) hs
  rw [add_sub_cancel_right] at h₃
  let u := Contact.normal n i
  have hl : apothem n • u + (-edge) • turn u ∈ R.pts := h₃.symm ▸ h₁
  have hu : apothem n • u + edge • turn u ∈ R.pts := h₄.symm ▸ h₂
  rw [abs_le] at hz
  have hm := R.convex hl hu (sub_nonneg.mpr hz.2) (by linarith : 0 ≤ edge+z)
    (by unfold edge; ring)
  convert hm using 1
  unfold u edge
  module

end Polygon.Capacity.Side
