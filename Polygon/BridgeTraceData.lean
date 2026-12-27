import Polygon.BridgeTraceMatch
import Polygon.BridgeSideGeometry

/-! # Boundary data from canonical limits -/
noncomputable section
namespace Polygon.SideKernel
open Filter Set Topology Capacity Clusters CornerRate.Kernel OrbitMark

variable {n : ℕ} [NeZero n] {R : Body} {g : ℕ → Boundary R → ℝ} {q : ℝ → ℝ}

lemma mirror (hR : Regular n R) :
    Invariant R (reflection.trans (OrbitMark.shift (1:Fin n))) :=
  ⟨(invariant_shift hR 1).1.comp (invariant_reflection hR).1,fun t x =>
    ((invariant_reflection hR).2 t x).trans ((invariant_shift hR 1).2 t (reflection x))⟩

theorem Traces.symmetry (h : Traces R g) (hn : 3 ≤ n) (hR : Regular n R) :
    Side.Symmetry hn hR g where
  rotate i _ hx := h.matching (invariant_shift hR (-i)) (side_shift hn hR i hx)
  reflect _ hx := h.matching (mirror hR) (side_reflect hn hR hx)

def Ground (n : ℕ) [NeZero n] (R : Body) (q : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → Tendsto
    (fun r : ℝ => (pointMode R 0 (Chord.point n s r)/r)^2)
    (𝓝[>] (0:ℝ)) (𝓝 (q s))

omit [NeZero n] in
lemma Traces.ground_map (h : Traces R g) {Q : Plane ≃ₗᵢ[ℝ] Plane} (hQ : Invariant R Q)
    {p z : Boundary R} (he : Q p.val = z.val) : g 0 p = g 0 z := by
  have ht : Tendsto Q (𝓝[interior R.pts] p.val) (𝓝[interior R.pts] z.val) := by
    rw [← he,tendsto_nhdsWithin_iff]
    exact ⟨Q.continuous.continuousWithinAt,eventually_mem_nhdsWithin.mono fun _ hx => hQ.1 hx⟩
  haveI := boundary_ne p
  apply tendsto_nhds_unique (h 0 p)
  refine ((h 0 z).comp ht).congr fun x => ?_
  simp only [Function.comp_apply]
  have e := ground_square hQ x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with hx|hx <;> rw [hx]
  simp

theorem Traces.one (h : Traces R g) (hn : 3 ≤ n) (hR : Regular n R)
    (ground : Ground n R q) (hq : Hinge.Weight q) (p : Boundary R) : g 0 p = 1 := by
  obtain ⟨i,s,hs,rfl⟩ := Side.point_cover hn hR p
  rw [h.ground_map (invariant_shift hR (-i)) (side_shift hn hR i hs)]
  let f := g 0 ∘ Side.point hn hR (Side.zeroSide hn)
  have open_eq : EqOn f (fun _ => 1) (Ioc (0:ℝ) (1/2)) := by
    intro t ht
    have ht' : t < 1 := by linarith [ht.2]
    have a := ground t ht.1 ht'
    apply tendsto_nhds_unique ((h 0 _).comp (side_normal hn hR ht.1 ht'))
    refine (tendsto_const_nhds (x := (1:ℝ))).congr' ?_
    filter_upwards [a.eventually (Ioi_mem_nhds (hq.pos t ht.1 ht.2))] with r hr
    have hnz : pointMode R 0 (Chord.point n t r) ≠ 0 := by
      intro he
      simp [he] at hr
    exact (div_self hnz).symm
  have hc := open_eq.closure ((h.cont 0).comp (Side.point_cont hn hR _)) continuous_const
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1/2)] at hc
  by_cases hs' : s ≤ 1/2
  · exact hc ⟨hs.1,hs'⟩
  rw [h.ground_map (mirror hR) (side_reflect hn hR hs)]
  exact hc (show 1-s ∈ Icc (0:ℝ) (1/2) from ⟨by linarith [hs.2],by linarith⟩)

theorem Traces.boundary (h : Traces R g) (hn : 3 ≤ n) (hR : Regular n R)
    (ground : Ground n R q) (hq : Hinge.Weight q) :
    BoundaryValues hn hR g q := by
  intro s hs ht j
  have a := ground s hs ht
  have b := ((h j _).comp (side_normal hn hR hs ht)).pow 2
  refine (a.mul b).congr' ?_
  have hd := (h 0 _).comp (side_normal hn hR hs ht)
  rw [h.one hn hR ground hq] at hd
  filter_upwards [hd.eventually (Ioi_mem_nhds zero_lt_one)] with r hr
  have hnz : pointMode R 0 (Chord.point n s r) ≠ 0 := by
    intro he
    simp [he] at hr
  simp only [Function.comp_apply,← mul_pow]
  congr 1
  field_simp

end Polygon.SideKernel
