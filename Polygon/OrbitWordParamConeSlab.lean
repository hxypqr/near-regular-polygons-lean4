import Polygon.OrbitWordParamConeCritical

/-! # Uniform compact tests around a strictly diffractive itinerary -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}

namespace Slab

variable {D L : ℝ}

def Supported (W : Slab) := ∀ t, W.hi ≤ t → W.χ t = 0

lemma localize (hD : 0 < D) (hL : L < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Slab, W.Supported ∧ L < W.lo ∧ D-ε < W.lo ∧ W.hi < D+ε ∧
      ∀ᶠ t in 𝓝 D, W.Captures t := by
  let d := min (min D (D-L)) ε / 4
  have hd : 0 < d := by unfold d;have := sub_pos.mpr hL;positivity
  have hd' : 4*d ≤ D := by unfold d;linarith [min_le_left (min D (D-L)) ε,min_le_left D (D-L)]
  have hl : 4*d ≤ D-L := by unfold d;linarith [min_le_left (min D (D-L)) ε,min_le_right D (D-L)]
  have hu : 4*d ≤ ε := by unfold d;linarith [min_le_right (min D (D-L)) ε]
  let b : ContDiffBump D := ⟨d,2*d,hd,by linarith⟩
  have hb (x : ℝ) (hx : 2*d < dist x D) :
      (fun t : ℝ => (b t : ℂ)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(show Continuous (fun t => dist t D) by fun_prop).continuousAt.eventually
      (eventually_gt_nhds hx)] with t ht
    rw [b.zero_of_le_dist ht.le,Complex.ofReal_zero]
  let W : Slab := ⟨D-3*d,D+3*d,by linarith,by linarith,fun t => ↑(b t),
    Complex.ofRealCLM.contDiff.comp b.contDiff,
    hb _ (by rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]
             linarith),
    hb _ (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
             linarith)⟩
  have hsup : W.Supported := by
    intro t ht
    change D+3*d ≤ t at ht
    exact (hb _ (show 2*d < dist t D by rw [Real.dist_eq];linarith [le_abs_self (t-D)])).eq_of_nhds
  refine ⟨W,hsup,show L < D-3*d by linarith,show D-ε < D-3*d by linarith,
    show D+3*d < D+ε by linarith,?_⟩
  filter_upwards [Metric.ball_mem_nhds D hd] with t ht
  have he := abs_lt.mp (show |t-D| < d by simpa only [Metric.mem_ball,Real.dist_eq] using ht)
  refine ⟨show D-3*d < t by linarith [he.1],show t < D+3*d by linarith [he.2],?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with y hy
  change (b y : ℂ) = 1
  rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),Complex.ofReal_one]

def Arrival (W : Slab) (L : ℝ) (S : Finset ℤ) (x : Rays) :=
  W.Clear S L x ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧ W.Captures (x.2.1+x.2.2)

lemma arrival_near (hw : Legal (w,ψ)) (hr : 0 < r) (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Slab) (L : ℝ) (S : Finset ℤ), W.Supported ∧ L < W.lo ∧
      r+s-ε < W.lo ∧ W.hi < r+s+ε ∧
      ∀ᶠ x in 𝓝 (((w,ψ),(r,s)) : Rays), W.Arrival L S x := by
  obtain ⟨S,L,_,hL,h⟩ := stable_gap hw hr hs
  obtain ⟨W,hsup,hL',hl,hu,hW⟩ := localize (add_pos hr hs) hL hε
  have hf : Continuous (fun z : Rays => z.2.1) := by fun_prop
  have hg : Continuous (fun z : Rays => z.2.2) := by fun_prop
  let x : Rays := ((w,ψ),(r,s))
  refine ⟨W,L,S,hsup,hL',hl,hu,?_⟩
  filter_upwards [h,(hf.tendsto x).eventually (eventually_gt_nhds hr),
    (hg.tendsto x).eventually (eventually_gt_nhds hs),((hf.add hg).tendsto x).eventually hW]
    with z hz h₁ h₂ h₃
  exact ⟨⟨hL',hz.1,hz.2⟩,h₁,h₂,h₃⟩

end Slab

end Polygon.Transfer.NormalForm.Cone
