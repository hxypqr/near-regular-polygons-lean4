import Polygon.FromCapacity
import Polygon.CapacityCost

/-! Uniform Hölder control follows from a subsequential sector estimate.
The removed body need only be convex. At zero cost the strict domain
monotonicity theorem identifies the two nested domains exactly. -/
noncomputable section
namespace Polygon
open Metric Filter Real Topology MeasureTheory Clusters Capacity

variable {n : ℕ} {R : Body} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A geometric and variational input on each positive-loss sequence.
Only the ground-state projection energy in the removed sectors is used. -/
def SectorData (D : Atlas n R E) (p : ℝ) : Prop :=
  ∀ K : ℕ → Body, Approaches K R → (∀ i, 0 < loss D.Q (K i)) →
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (H V : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
        (P : ∀ i, Pair H V (eigen (D.Q (K (φ i)))) (eigen (K (φ i)))),
        Nonempty (CompactInput P) ∧
          Sectors (D.Q ∘ (K ∘ φ)) (K ∘ φ) (fun i => (P i).energy 0) p

omit [FiniteDimensional ℝ E] in
theorem uniform_sector_cost (D : Atlas n R E) (hs : eigen R 0 < eigen R 1)
    {α : ℝ} (ha : 0 < α) (h : SectorData D (1/α)) :
    ∃ s L : ℝ, 0 < s ∧ 0 < L ∧ ∀ K, gap K R < s →
      hausdorffDist (D.Q K).pts K.pts ≤ L * loss D.Q K ^ α := by
  by_contra! hb
  choose K hk hbad using fun i : ℕ =>
    hb (step i) ((i:ℝ)+1) (step_pos i) (by positivity)
  have hp (i) : 0 < loss D.Q (K i) := by
    have hge := eigen_mono (D.encloses (K i)) 0 (Trials.exists_admissible _ _)
    rcases hge.eq_or_lt with he|he
    · have hset := strict_unconditional (D.encloses (K i)) he
      have h' := hbad i
      rw [hset,hausdorffDist_self_zero,loss,he,sub_self,Real.zero_rpow ha.ne',mul_zero] at h'
      exact False.elim (lt_irrefl _ h')
    exact sub_pos.mpr he
  have hl := approaches_of_lt hk
  obtain ⟨φ,hφ,H,V,hH,iH,hV,iV,P,⟨C⟩,hsec⟩ := h K hl hp
  obtain ⟨M,_,hm⟩ := vertex_gap D (hl.subseq hφ)
    (fun h => Selection.spectral_continuity scaled_inclusion h)
    (fun i => hp (φ i)) hs P C (by positivity : 0 < 1/α) hsec
  have he : Tendsto (fun i => (φ i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨i,hi,hi'⟩ := (hm.and (he.eventually_ge_atTop M)).exists
  simp only [Function.comp_apply,one_div,inv_inv] at hi
  rw [hausdorffDist_comm] at hi
  exact (hbad (φ i)).not_ge
    (hi.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (hp _).le _)))

/-- Only the polygon-to-polygon comparison is needed in addition to the
sector lower bounds and the qualitative chart data. -/
structure PolygonEstimate (D : Atlas n R E) where
  r : ℝ
  C : ℝ
  radius : 0 < r
  pos : 0 < C
  polygon : ∀ P Q, NGon n P → NGon n Q → gap P R < r → gap Q R < r →
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) Q.pts ≤
      C * ‖D.p Q - D.p P‖ ^ (1 / (n:ℝ))

def geometry_of_sectors (D : Chart n R E) (hs : eigen R 0 < eigen R 1)
    (G : PolygonEstimate D.toAtlas)
    (h : ∀ α : ℝ, 0 < α → α < ((n:ℝ)-2)/(2*n) → SectorData D.toAtlas (1/α)) :
    Geometry D :=
  ⟨G.r,G.C,G.radius,G.pos,G.polygon,fun α ha hu =>
    uniform_sector_cost D.toAtlas hs ha (h α ha hu)⟩

variable {Ω Ξ : Type} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem stability_from_sectors (hn : 3 ≤ n) (hR : Regular n R)
    (shape : Erosion.Geometry n R Ξ) (D : Atlas n R E) (hjets : Generation D.a n)
    (complete : ∀ H, ∃ r : ℝ, ∀ j, j < D.m H ↔ eigen R j ≤ r)
    (g : ℕ → Boundary R → ℝ) (s : Boundary R → ℝ)
    (q : ℝ → ℝ) (X : Ω → ℝ)
    (hsimple : eigen R 0 < eigen R 1)
    (proj : RotatedInputs D g (HingeCut s q))
    (hc : ∀ j, Continuous (g j)) {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hg : ∀ j x, (g j x)^2 ≤ C*(eigen R j)^p)
    (fold : Folding R g s) (bridge : Hinge.Bridge ν X q fold.profile)
    (G : PolygonEstimate D)
    (sectors : ∀ α : ℝ, 0 < α → α < ((n:ℝ)-2)/(2*n) → SectorData D (1/α))
    {α : ℝ} (ha : Exponent n α) : Stability n R α := by
  let A := shape.coefficients
  let B := D.chart hjets
  have S := variationalFacts Trials.exists_admissible strict_unconditional
  have growth := growth_of_power hc (eigen_nonneg R) hp hC hg
  have limits := boundary_limits_rotated proj growth
    (fun h => Selection.spectral_continuity scaled_inclusion h) hsimple
  have shifts := shift_data_of_hinge_cuts B limits growth (eigen_nonneg R) (fun _ h => heat_summable R h)
    bridge (fold.side growth hc)
  have cuts := cut_limits_of_shifts B S complete
    (fun _ h => Selection.spectral_continuity scaled_inclusion h) shifts
  exact finite_spectrum hn hR S (Selection.finite_compactness R) A B cuts
    (geometry_of_sectors B hsimple G sectors) ha

end Polygon
