import Polygon.BridgeCoordinates
import Polygon.BridgeResult

/-! The event that a radial comparison path meets none of the other
walls. The base wall is omitted because the vertical process already
has the positive-bridge law. This also handles paths with zero height. -/
noncomputable section
namespace Polygon.Hinge.Tent
open Set Real Chord Contact Tangential Topology MeasureTheory Filter
variable {n : ℕ} [NeZero n] {R : Body}

def strip (n : ℕ) [NeZero n] := ⋂ i : {i : Fin n // i ≠ 0}, below i.val

theorem strip_iff (hn : 3 ≤ n) (hR : Regular n R)
    {s x y : ℝ} (hs : 0 < s) (hs' : s < 1) (hy : 0 ≤ y)
    (hd : x^2+y^2 < 1) :
    point n (s+x) y ∈ strip n ↔ -slope n*y < s+x ∧ s+x < 1+slope n*y := by
  rw [← prev_iff hn,← next_iff hn,strip,mem_iInter]
  constructor
  · exact fun h => ⟨h ⟨_,(Frame.adjacent_ne hn 0).1⟩,h ⟨_,by simpa using
      (Frame.adjacent_ne hn 0).2.1⟩⟩
  rintro ⟨hl,hr⟩ i
  rcases hy.eq_or_lt with rfl | hp
  · rw [prev_iff hn] at hl
    rw [next_iff hn] at hr
    simp only [mul_zero,add_zero] at hl hr
    rw [point,zero_smul,sub_zero,← foot hn]
    exact base_below hn hl hr _ i.property
  · have h := contained hn hR hs hs' ((base_iff hn _ _).mpr hp) hl hr
      (by rwa [point_dist hn])
    exact (inside hn hR _).mp h i.val

def survivalSet (n : ℕ) [NeZero n] (h s : ℝ) :=
  {p : Curve × Curve | ∀ u : Time, point n (s+h*p.1 u) (h*p.2 u) ∈ strip n}

theorem survival_open (n : ℕ) [NeZero n] (h s : ℝ) :
    IsOpen (survivalSet n h s) := by
  let f (p : (Curve × Curve) × Time) := point n (s+h*p.1.1 p.2) (h*p.1.2 p.2)
  have hc : Continuous f := by unfold f point; fun_prop
  have ho : IsOpen (strip n) := isOpen_iInter_of_finite fun i => below_open i.val
  have he : survivalSet n h s = (Prod.fst '' (f ⁻¹' (strip n)ᶜ))ᶜ := by
    ext p
    simp [survivalSet,Set.mem_image,f]
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ (ho.isClosed_compl.preimage hc)).isOpen_compl

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} (D : Excursion μ (slope n) E)

/-- The two trigonometric comparisons and the remote exit condition
follow from the actual reference polygon. -/
def experiment (hn : 3 ≤ n) (hR : Regular n R)
    {s h H : ℝ} (hs : 0 < s) (hs' : s < 1) (hh : 0 < h)
    (Y : ℝ → Ω → Curve) (hm : ∀ ε, Measurable (Y ε))
    (hp : ∀ ε, 0 < ε → ∀ ω t, 0 ≤ Y ε ω t)
    (hd : ∀ ε, 0 < ε → ∀ ω, dist (Y ε ω) (radius (D.Z ω)) ≤ ε)
    (T : Ω → Ω) (ht : MeasurePreserving T μ μ)
    (hflip : ∀ ω, D.b (T ω) = -D.b ω) (heven : ∀ ε ω, Y ε (T ω) = Y ε ω)
    (hl : Tendsto (fun ε => μ.real {ω | (D.b ω,Y ε ω) ∈ survivalSet n h s})
      (𝓝[>] (0:ℝ)) (𝓝 H)) : Experiment D h s H where
  Y := Y
  meas := hm
  nonneg := hp
  coupling := hd
  reflect := T
  preserves := ht
  flip := hflip
  even := heven
  inside ε := {ω | (D.b ω,Y ε ω) ∈ survivalSet n h s}
  meas_inside ε _ := (D.measurable.prodMk (hm ε)) (survival_open n h s).measurableSet
  survival := hl
  adjacent ε _ ω hω u := by
    have hin := mem_iInter.mp (show point n (s+h*D.b ω u) (h*Y ε ω u) ∈ strip n from hω u)
    exact ⟨(prev_iff hn _ _).mp (hin ⟨_,(Frame.adjacent_ne hn 0).1⟩),
      (next_iff hn _ _).mp (hin ⟨_,by simpa using (Frame.adjacent_ne hn 0).2.1⟩)⟩
  remote ε he ω hω h := by
    by_contra! hn'
    exact hω fun u => (strip_iff hn hR hs hs'
      (mul_nonneg hh.le (hp ε he ω u)) (hn' u)).mpr (h u)

end Polygon.Hinge.Tent
