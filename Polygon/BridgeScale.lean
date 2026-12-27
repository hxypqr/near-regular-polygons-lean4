import Polygon.BridgeKernel

/-! Scaling towards the left endpoint leaves every other open
half-plane invariant. Thus a single fixed positive time gives a
uniform lower estimate near the vertex. -/
noncomputable section
namespace Polygon.SideKernel
open Set Real Chord Contact Tangential Filter Topology Hinge.Tent MeasureTheory Clusters

variable {n : ℕ} [NeZero n] {x y k : ℝ}

lemma shrink (hn : 3 ≤ n) (hk : 0 < k) (hk' : k ≤ 1)
    (hp : point n x y ∈ Hinge.Tent.strip n) : point n (k*x) (k*y) ∈ Hinge.Tent.strip n := by
  have he : point n (k*x) (k*y) =
      (1-k) • vertex n 0 + k • point n x y := by
    unfold point
    module
  rw [he]
  apply mem_iInter.mpr
  intro i
  have hi : dot (normal n i.val) (point n x y) < apothem n := mem_iInter.mp hp i
  have hz : dot (normal n i.val) (vertex n 0) ≤ apothem n :=
    (reference_frame hn).vertex_mem 0 i.val
  change dot (normal n i.val) _ < _
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_lt_mul_of_pos_left hi hk,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hk')]

variable {Ω E V : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Body}
  {D : Excursion μ (Chord.slope n) E} (P : Joint D V)

theorem scale_survival (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (s ε : ℝ) : P.survival 1 (s/√t) ε ≤ P.survival t s ε := by
  refine measureReal_mono ?_
  intro ω hω u
  have h₁ := shrink hn (sqrt_pos.mpr ht) (sqrt_le_one.mpr ht') (hω u)
  change point n (√t * (s/√t+√(2*1)*D.b ω u)) (√t * (√(2*1)*P.Y ε ω u)) ∈ Hinge.Tent.strip n at h₁
  change point n (s+√(2*t)*D.b ω u) (√(2*t)*P.Y ε ω u) ∈ Hinge.Tent.strip n
  rw [mul_one,mul_add,mul_div_cancel₀ _ (sqrt_pos.mpr ht).ne',← mul_assoc,← mul_assoc,
    mul_comm (√t) (√2),← sqrt_mul (by positivity)] at h₁
  exact h₁

variable {P} {g : ℕ → Boundary R → ℝ} {f : Boundary R → ℝ}
    {F : Folding R g f} {q : ℝ → ℝ}

lemma Values.limit (data : Values P F q) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hs' : s < 1) :
    Tendsto (P.survival t s) (𝓝[>] (0:ℝ)) (𝓝 (q s * F.profile t s)) := by
  obtain ⟨U,hU,hu⟩ := data s hs hs'
  exact survive ht (fun j => g j (F.γ s)) hU hu

theorem Values.scale_bound (data : Values P F q) (hn : 3 ≤ n) {s t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 0 < s) (hs' : s < √t) :
    q (s/√t)*F.profile 1 (s/√t) ≤ q s * F.profile t s :=
  le_of_tendsto_of_tendsto' (data.limit one_pos (by positivity)
    ((div_lt_one (sqrt_pos.mpr ht)).mpr hs')) (data.limit ht hs
      (hs'.trans_le (sqrt_le_one.mpr ht'))) (scale_survival P hn ht ht' s)

end Polygon.SideKernel
