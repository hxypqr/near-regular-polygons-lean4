import Polygon.CapacityGradientInputs

/-! Local area of the literal plane cuts is O(E), including the case
of zero projection energy. No convergence of normalized data is used. -/
noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Side Clusters OrbitMark
open scoped Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {q : ℝ → ℝ} {n : ℕ} {R : Body} {K : ℕ → Body}
    {b : Boundary R → Ω}


lemma Side.Field.coercive {G : ℕ → ℝ → ℝ → ℝ} {f : ℕ → ℝ → ℝ} {a c : ℝ}
    (hg : Field G (fun x => q (fold x)) a c) (hq : Hinge.Weight q)
    (ha : 0 < a) (hac : a < c) (hc : c < 1) (hf : Contact f)
    (ht : TendstoUniformlyOn f (fun _ => 0) atTop (Icc a c)) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ k in atTop, m * (∫ x in a..c, f k x) ≤ stripEnergy (G k) (f k) a c := by
  obtain ⟨hqc,hqp⟩ := weight_inside hq ha hc
  obtain ⟨z,hz,hl⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hac.le) hqc
  have hm := half_pos (hqp z hz)
  have hf' := hf.compact ha hac hc
  have hlim := hg.limit (hf'.mono fun _ hi => hi.2) ht
  refine ⟨_,hm,?_⟩
  filter_upwards [hg.cont,hf',Metric.tendstoUniformlyOn_iff.mp hlim _ hm] with k hg' fk hv
  have hi := (average_cont hg' fk.1).mul fk.1
  have hstrip := strip_eq (G k) (f k) 1 a c
  simp only [div_one] at hstrip
  rw [hstrip,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hac.le
    ((fk.1.intervalIntegrable_of_Icc hac.le).const_mul _) (hi.intervalIntegrable_of_Icc hac.le)
  intro x hx
  have hlt := hv x hx
  have hq' : q (fold z) ≤ q (fold x) := hl hx
  rw [Real.dist_eq,abs_lt] at hlt
  exact mul_le_mul_of_nonneg_right (by linarith) (fk.2 x hx)

theorem GradientPatches.area {hn : 3 ≤ n} {hR : Regular n R} {F : Frames n R K}
    (h : GradientPatches hn hR F D b q) (hq : Hinge.Weight q)
    (i : Fin n) {a c : ℝ} (ha : 0 < a) (hac : a < c) (hc : c < 1) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ d ∈ Ioo (0:ℝ) r, ∀ᶠ k in atTop,
      volume (cut (F.c i k) (F.v i k) (aligned (K k) R) a c d) ≤
        ENNReal.ofReal (M * (P k).energy 0) := by
  obtain ⟨J,X,Z,hg,hE,_⟩ := h.removed.density.framePatches i a c ha hac hc
  obtain ⟨r,hr,hv⟩ := F.area i ha hac hc
  obtain ⟨m,hm,hm'⟩ := hg.field.coercive hq ha hac hc (F.contacts i) (F.uniform i ha hac hc)
  refine ⟨r,m⁻¹,hr,inv_pos.mpr hm,fun d hd => ?_⟩
  filter_upwards [hv d hd,hE,hm'] with k hk he hl
  rw [hk]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hm).mpr (hl.trans he))

end Polygon.Capacity
