import Polygon.BridgeEdgeFrame
import Polygon.CapacityInteriorUniform

/-! # Lower graph of the enclosed body in a common fixed-height strip -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Contact Tangential OrbitMark
open Set Filter Topology Metric Real

variable {n : ℕ} [NeZero n] {R A : Body} {K P : ℕ → Body} {a b : ℝ}

lemma segment_horizontal {D : Body} {c v : Plane} {y : ℝ} (hab : a < b)
    (ha : frame c v (a,y) ∈ interior D.pts) (hb : frame c v (b,y) ∈ interior D.pts) :
    ∀ x ∈ Icc a b, frame c v (x,y) ∈ interior D.pts := by
  have hc : Convex ℝ {x | frame c v (x,y) ∈ interior D.pts} := by
    intro x hx z hz u t hu ht h
    have H := D.convex.interior hx hz hu ht h
    rw [← frame_combo c v (x,y) (z,y) h] at H
    change frame c v (u • x+t • z,u • y+t • y) ∈ interior D.pts at H
    rw [← add_smul,h,one_smul] at H
    exact H
  have hh := hc.segment_subset (x:=a) (y:=b) ha hb
  rw [segment_eq_Icc hab.le] at hh
  exact fun _ hx => hh hx

lemma deep {D : Body} {c v : Plane} {x t : ℝ}
    (hi : frame c v (x,t) ∈ interior D.pts) :
    ∀ y ∈ Ioc (height (frame c v ⁻¹' D.pts) x) t, frame c v (x,y) ∈ interior D.pts := by
  intro y hy
  obtain ⟨r,hr,hr'⟩ := exists_lt_of_csInf_lt (show {r | (x,r) ∈ frame c v ⁻¹' D.pts}.Nonempty
    from ⟨t,show frame c v (x,t) ∈ D.pts from interior_subset hi⟩) hy.1
  have htr : 0 < t-r := sub_pos.mpr (hr'.trans_le hy.2)
  let s := (y-r)/(t-r)
  have hs : 0 < s := div_pos (sub_pos.mpr hr') htr
  have hs' : s ≤ 1 := (div_le_one htr).mpr (by linarith [hy.2])
  have hm := D.convex.combo_interior_self_mem_interior hi
    (show frame c v (x,r) ∈ D.pts from hr) hs (sub_nonneg.mpr hs') (by ring)
  rw [← frame_combo c v (x,t) (x,r) (by ring : s+(1-s)=1)] at hm
  change frame c v (s • x+(1-s) • x,s • t+(1-s) • r) ∈ interior D.pts at hm
  rw [← add_smul,add_sub_cancel,one_smul,smul_eq_mul,smul_eq_mul,
    show s*t+(1-s)*r=y by unfold s;field_simp;ring] at hm
  exact hm

omit [NeZero n] in
lemma inside_height (hn : 3 ≤ n) (hR : Regular n R) (F : Frames n R K)
    (S : Family A R P K) (i : Fin n) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ d > 0, ∀ t ∈ Ioo (0:ℝ) d, (∀ x ∈ Icc a b, ∀ y ∈ Ioo (0:ℝ) t,
      frame (anchor i) (normal n i) (x,y) ∈ interior R.pts) ∧
      ∀ᶠ k in atTop, ∀ x ∈ Icc a b, ∀ y ∈ Ioc (height (F.bodies i k) x) t,
        frame (F.c i k) (F.v i k) (x,y) ∈ interior (aligned (K k) R).pts := by
  have h₀ : (0 : Plane) ∈ interior R.pts :=
    interior_maximal (ball_subset_closedBall.trans (Contact.inball hn hR))
      isOpen_ball (mem_ball_self (geom hn).2.2.2)
  have hi := normal_interior (geom hn).2.2.2 h₀ (regular_span hn hR i)
  obtain ⟨s,hs,hs'⟩ := hi _ ⟨ha,hab.trans hb⟩
  obtain ⟨r,hr,hr'⟩ := hi _ ⟨ha.trans hab,hb⟩
  refine ⟨min s r,lt_min hs hr,fun t ht => ⟨?_,?_⟩⟩
  · intro x hx y hy
    exact segment_horizontal hab (hs' y ⟨hy.1,hy.2.trans (lt_min_iff.mp ht.2).1⟩)
      (hr' y ⟨hy.1,hy.2.trans (lt_min_iff.mp ht.2).2⟩) _ hx
  have hm (z : ℝ) (hz : frame (anchor i) (normal n i) (z,t) ∈ interior R.pts) :
      ∀ᶠ k in atTop, frame (F.c i k) (F.v i k) (z,t) ∈ interior (aligned (K k) R).pts := by
    obtain ⟨ρ,hρ,hρ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
    filter_upwards [S.near.inside (isCompact_closedBall ..) hρ',
      (frame_tendsto F i (tendsto_const_nhds (x:=z)) (tendsto_const_nhds (x:=t))).eventually
        (closedBall_mem_nhds _ hρ)] with k hk hk'
    exact hk hk'
  filter_upwards [hm _ (hs' t ⟨ht.1,(lt_min_iff.mp ht.2).1⟩),
    hm _ (hr' t ⟨ht.1,(lt_min_iff.mp ht.2).2⟩)] with k h₁ h₂ x hx
  exact deep (segment_horizontal hab h₁ h₂ x hx)

end SideKernel.Edge
end Polygon
