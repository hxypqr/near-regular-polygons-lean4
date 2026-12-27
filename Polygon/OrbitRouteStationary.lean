import Polygon.OrbitRouteMirrors
import Polygon.OrbitRouteCenters

/-! # Stationarity on a closed polygon, including face interiors

Stationarity is tested on two-sided straight variations within the
closed set. At an interior sample it entails full momentum matching.
At a non-corner boundary sample only the tangential variation is
needed. In dimension two this allows just a straight continuation or
one additional specular reflection in that edge. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set Filter Topology OrbitMark CornerRate Tail.Fan
open Angular NormalForm.Sectors

variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i : Fin n}
    {a b p u v : Plane}

def CriticalAt (K : Body) (f : Plane → ℝ) (p : Plane) : Prop :=
  ∀ d : Plane, (∀ᶠ t : ℝ in 𝓝 0, p + t • d ∈ K.pts) →
    deriv (fun t : ℝ => f (p + t • d)) 0 = 0

def broken (a b p : Plane) := dist p a + dist p b

lemma dist_first (ha : p ≠ a) (d : Plane) :
    HasDerivAt (fun t : ℝ => dist (p+t • d) a) (inner ℝ (unitDir (p-a)) d) 0 := by
  have hf : HasDerivAt (fun t : ℝ => p+t • d-a) d 0 :=
    by simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add p).sub_const a
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha)
  have ht := hf.norm_sq.sqrt (by simpa only [zero_smul,add_zero] using pow_ne_zero 2 hn)
  simp only [sqrt_sq (norm_nonneg _),zero_smul,add_zero] at ht
  simp only [dist_eq_norm,unitDir,real_inner_smul_left]
  convert ht using 1
  ring

theorem CriticalAt.tangent (h : CriticalAt K (broken a b) p) (ha : p ≠ a) (hb : p ≠ b)
    (d : Plane) (hd : ∀ᶠ t : ℝ in 𝓝 0, p + t • d ∈ K.pts) :
    inner ℝ (unitDir (p-a)) d = inner ℝ (unitDir (b-p)) d := by
  have h₀ := (dist_first ha d).add (dist_first hb d)
  have he := h₀.deriv.symm.trans (h d hd)
  have hn : unitDir (p-b) = -unitDir (b-p) := by
    rw [unitDir,← neg_sub b p,norm_neg,smul_neg]
    rfl
  rw [hn,inner_neg_left] at he
  linarith

theorem CriticalAt.interior_case (h : CriticalAt K (broken a b) p) (ha : p ≠ a)
    (hb : p ≠ b) (hp : p ∈ interior K.pts) : unitDir (p-a) = unitDir (b-p) := by
  apply ext_inner_right ℝ
  intro d
  have hh : ContinuousAt (fun t : ℝ => p+t • d) 0 := by fun_prop
  exact h.tangent ha hb d (hh.eventually (by simpa using mem_interior_iff_mem_nhds.mp hp))

lemma edge_variation (H : Arena z K) (hp : p ∈ edge z i) :
    ∀ᶠ t : ℝ in 𝓝 0, p + t • movedSide i z ∈ K.pts := by
  obtain ⟨a,b,ha,hb,he,hp'⟩ := hp
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hb) ha] with t ht
  have h₁ : 0 < a-t := sub_pos.mpr ht.2
  have h₂ : 0 < b+t := by linarith [ht.1]
  have hh : p + t • movedSide i z ∈ edge z i := by
    refine ⟨a-t,b+t,h₁,h₂,by linarith,?_⟩
    rw [← hp',show movedSide i z = point (i+1) z - point i z from rfl]
    module
  exact K.compact.isClosed.closure_eq ▸ (H.edge_mem hh).1

lemma unit_tangent_cases (G : Tail.Fan.NormalData K z) (i : Fin n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ht : inner ℝ u (movedSide i z) = inner ℝ v (movedSide i z)) :
    u = v ∨ u = reflect z i v := by
  have ht' : CornerRate.tangent (theta z i) u = CornerRate.tangent (theta z i) v := by
    have hp : 0 < ‖chord z i‖ :=
      (G.side_pos i).trans_eq ((G.length i).symm.trans (chord_tangent G i))
    change inner ℝ u (chord z i) = inner ℝ v (chord z i) at ht
    rw [frame_pair (theta z i),frame_pair (theta z i),chord_face G,chord_tangent G,
      mul_zero,mul_zero,add_zero,add_zero] at ht
    exact mul_right_cancel₀ hp.ne' ht
  have he := frame_norm (theta z i) u
  rw [ht',hu,← hv,← frame_norm (theta z i) v] at he
  have hh := (sq_eq_sq_iff_eq_or_eq_neg).mp (add_left_cancel he)
  rcases hh with hh|hh
  · exact .inl (polar_unique _ hh ht')
  right
  have he' : reflectSide i z (point i z+v) - point i z = reflect z i v := by
    rw [reflectSide,reflect,add_sub_cancel_left]
    abel
  have hf := reflect_components G i (point i z+v) (point i z) rfl
  rw [he',add_sub_cancel_left] at hf
  exact polar_unique _ (hh.trans hf.1.symm) (ht'.trans hf.2.symm)

theorem CriticalAt.continuation (h : CriticalAt K (broken a b) p)
    (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (ha : p ≠ a) (hb : p ≠ b) (hp : p ∈ K.pts) (hne : ∀ j, p ≠ point j z) :
    unitDir (p-a) = unitDir (b-p) ∨
      ∃ i, p ∈ edge z i ∧ unitDir (p-a) = reflect z i (unitDir (b-p)) := by
  by_cases hi : p ∈ interior K.pts
  · exact .inl (h.interior_case ha hb hi)
  rw [H.strict] at hi
  push Not at hi
  obtain ⟨i,hi⟩ := hi
  have he := ((H.active hp (((H.inside p).mp hp i).antisymm hi)).resolve_left (hne i)).resolve_left
    (hne (i+1))
  have hv := h.tangent ha hb _ (edge_variation H he)
  exact (unit_tangent_cases G i (unit_norm (sub_ne_zero.mpr ha))
    (unit_norm (sub_ne_zero.mpr hb.symm)) hv).imp_right (fun ht => ⟨i,he,ht⟩)

end Polygon.Transfer.Shear.Billiard
