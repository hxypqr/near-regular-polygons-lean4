import Polygon.ReferenceFrame


/-! The circumscribed polygons of §8. Every selection is made on individual
bodies, independently of sequences used in compactness arguments. -/
noncomputable section
namespace Polygon.Contact
open Real Tangential Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {R : Body}

lemma scaled (hn : 3 ≤ n) (K : Body) :
    ∃ Q : Body, NGon n Q ∧ K.pts ⊆ Q.pts := by
  obtain ⟨M,hM⟩ := K.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  have ha := (geom hn).2.2.2
  let c := (|M|+1)/apothem n
  have hc : 0 < c := by unfold c; positivity
  let b := fun _ : Fin n => c * apothem n
  let v := fun i => c • vertex n i
  have h := reference_frame hn
  have hf : Frame (normal n) b v := by
    refine ⟨?_,?_,?_,h.joint⟩
    · intro i
      unfold v
      rw [map_smul,smul_eq_mul,h.start]
    · intro i
      unfold v
      rw [map_smul,smul_eq_mul,h.finish]
    · intro i j hi hj
      unfold v
      rw [map_smul,smul_eq_mul]
      exact mul_lt_mul_of_pos_left (h.strict i j hi hj) hc
  have hs : K.pts ⊆ region (normal n) b := by
    intro x hx i
    have ht : ‖x‖ ≤ M := hM x hx
    apply (bound (normal n i) x (ray_norm zero_le_one _)).trans
    unfold b c
    rw [div_mul_cancel₀ _ ha.ne']
    linarith [le_abs_self M]
  obtain ⟨Q,hq,hg⟩ := hf.polygon hn hs
  exact ⟨Q,hg,by rw [hq]; exact hs⟩

omit [NeZero n] in
lemma radial_data (hn : 3 ≤ n) (hR : Regular n R) {K : Body}
    (ha : 2*hausdorffDist K.pts R.pts < apothem n) (i : Fin n) :
    Nonempty (Data K (normal n i) (apothem n) (2*hausdorffDist K.pts R.pts)) := by
  rcases hausdorffDist_nonneg (s := K.pts) (t := R.pts) |>.eq_or_lt with h|h
  · have hKR := (K.compact.isClosed.hausdorffDist_zero_iff_eq R.compact.isClosed
      (hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty R.nonempty
        K.compact.isBounded R.compact.isBounded)).mp h.symm
    have hu : ‖normal n i‖ = 1 := ray_norm zero_le_one _
    have hs (x : Plane) (hx : x ∈ K.pts) : ⟪normal n i,x⟫ ≤ apothem n := by
      rw [hKR,halfplanes hn hR] at hx
      rw [normal,ray_inner]
      exact hx _ ⟨i,rfl⟩
    refine ⟨⟨apothem n,normal n i,?_,?_,hu,?_,?_,?_⟩⟩
    · rw [hKR]
      apply inball hn hR
      rw [mem_closedBall,dist_zero_right,norm_smul,hu,mul_one,
        Real.norm_of_nonneg (geom hn).2.2.2.le]
    · intro s hh
      simpa only [real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
        using hs _ hh
    · intro x hx
      simpa only [real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
        using hs x hx
    · simp [← h]
    · simp [← h]
  · exact regular hn hR ha (by linarith) i

structure Plan (n : ℕ) (K R : Body) where
  w : Fin n → Plane
  z : Fin n → Plane
  contains : ∀ x ∈ K.pts, ∀ i, ⟪w i,x⟫ ≤ ⟪w i,z i⟫
  near : 2 * hausdorffDist K.pts R.pts < apothem n → ∀ i,
    ∃ d : Data K (normal n i) (apothem n) (2 * hausdorffDist K.pts R.pts),
      w i = d.normal ∧ z i = d.radius • normal n i

def plan (hn : 3 ≤ n) (hR : Regular n R) (K : Body) : Plan n K R := by
  classical
  by_cases h : 2 * hausdorffDist K.pts R.pts < apothem n
  · let d := fun i => Classical.choice (radial_data hn hR h i)
    exact ⟨fun i => (d i).normal,fun i => (d i).radius • normal n i,
      fun x hx i => (d i).support x hx,fun _ i => ⟨d i,rfl,rfl⟩⟩
  · exact ⟨fun _ => 0, fun _ => 0, by simp, fun e => False.elim (h e)⟩

namespace Plan
variable {K : Body} (p : Plan n K R)
def offset (i : Fin n) : ℝ := ⟪p.w i,p.z i⟫
def vertices := corners p.w p.offset

theorem enclose (hn : 3 ≤ n) (p : Plan n K R) :
    ∃ Q : Body, NGon n Q ∧ K.pts ⊆ Q.pts ∧
      (Frame p.w p.offset p.vertices → Q.pts = region p.w p.offset) := by
  by_cases h : Frame p.w p.offset p.vertices
  · have hs : K.pts ⊆ region p.w p.offset := fun _ hx => p.contains _ hx
    obtain ⟨Q,hq,hg⟩ := h.polygon hn hs
    exact ⟨Q,hg,by rw [hq]; exact hs,fun _ => hq⟩
  · obtain ⟨Q,hq,hg⟩ := scaled hn K
    exact ⟨Q,hq,hg,fun e => False.elim (h e)⟩

def outer (p : Plan n K R) (hn : 3 ≤ n) : Body := (p.enclose hn).choose

theorem spec (p : Plan n K R) (hn : 3 ≤ n) :
    NGon n (p.outer hn) ∧ K.pts ⊆ (p.outer hn).pts ∧
    (Frame p.w p.offset p.vertices → (p.outer hn).pts = region p.w p.offset) :=
  (p.enclose hn).choose_spec
end Plan
end Polygon.Contact
