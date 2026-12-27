import Polygon.BridgeScale

/-! Vertex scaling via the actual open-side trace. The power estimate
is needed only for the single, unscaled excursion law. -/
noncomputable section
namespace Polygon.SideKernel
open Set Real Chord Contact Tangential Filter Topology Hinge Hinge.Tent MeasureTheory Clusters
variable {n : ℕ} [NeZero n] {Ω E V : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Body}
    {D : Excursion μ (Chord.slope n) E} {P : Joint D V} {g : ℕ → Boundary R → ℝ}
    {f : Boundary R → ℝ} {F : Folding R g f} {q : ℝ → ℝ}

theorem Values.one_wall (data : Values P F q) (hn : 3 ≤ n) (hR : Regular n R)
    {s t : ℝ} (ht : 0 < t) (hs : 0 < s) (hs' : s < 1) :
    q s * F.profile t s ≤ 1 - tail μ D.X (s/√(2*t)) := by
  have hh : 0 < √(2*t) := by positivity
  let M := experiment D hn hR hs hs' hh P.Y P.meas_Y
    (by intro ε _ ω u; simp [Joint.Y,radial]) (fun ε he ω =>
      radial_dist P.v _ P.unit (P.onSphere ε ω) ε he.le _) P.T P.preserves P.flip
    (by intro ε ω; rw [Joint.Y,Joint.Y,P.even,P.fixed]) (data.limit ht hs hs')
  refine le_of_tendsto_of_tendsto M.survival ((tendsto_const_nhds (x := (1:ℝ))).sub
    (D.exits_limit M.meas M.coupling (div_pos hs hh))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  have hl : M.L ε ⊆ (M.inside ε)ᶜ :=
    subset_trans subset_union_left (M.neighboring hh he)
  have hm := measureReal_mono (μ := μ) hl
  rw [probReal_compl_eq_one_sub (M.meas_inside _ he)] at hm
  change μ.real (M.inside ε) ≤ 1-μ.real (M.L ε)
  linarith

lemma power_rescale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ν : ℝ) :
    (s/√t)^(2*(ν-1)) = s^(2*(ν-1))*t^(1-ν) := by
  rw [Real.div_rpow hs.le (sqrt_nonneg _),div_eq_mul_inv,Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le,← Real.rpow_neg ht.le]
  congr 2
  ring

end Polygon.SideKernel
