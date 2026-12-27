import Polygon.OrbitRouteMovingBumps

/-! # Reassembly with the original finite labels

Normalization uses an extra smooth scalar term only where the unnormalized
mass is below one. The result is a global smooth family on parameter space
times the plane, even away from the polygons in question. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.FoldPartition
open Real Filter Topology Metric Set OrbitMark OrbitFactor MeasureTheory
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {n : ℕ} [NeZero n] {A : Layout n} (s : Finset (Node A))

def weight (i : Fin A.count) (a : space n × Plane) :=
  ∑ b ∈ s, if b.tag = i then b.val a.1 a.2 else 0

def total (a : space n × Plane) := ∑ i, weight s i a

lemma total_eq (a : space n × Plane) : total s a = ∑ b ∈ s, b.val a.1 a.2 := by
  unfold total weight
  rw [Finset.sum_comm]
  simp

lemma smooth_weight (i : Fin A.count) : ContDiff ℝ ∞ (weight s i) := by
  unfold weight
  refine ContDiff.sum (f := fun b : Node A => fun a : space n × Plane =>
    if b.tag = i then b.val a.1 a.2 else 0) fun b _ => ?_
  by_cases e : b.tag = i
  · simp only [if_pos e]
    exact b.smooth_val
  simp only [if_neg e]
  exact contDiff_const

lemma weight_nonneg (i : Fin A.count) (a : space n × Plane) : 0 ≤ weight s i a := by
  apply Finset.sum_nonneg
  intro b hb
  split
  · exact b.nonneg
  exact le_rfl

lemma total_nonneg (a : space n × Plane) : 0 ≤ total s a :=
  Finset.sum_nonneg fun i _ => weight_nonneg s i a

def extra : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def denom (a : space n × Plane) := total s a + extra (total s a)

lemma denom_pos (a : space n × Plane) : 0 < denom s a := by
  unfold denom
  rcases (total_nonneg s a).eq_or_lt with h|h
  · rw [← h,extra.one_of_mem_closedBall (mem_closedBall_self extra.rIn_pos.le)]
    norm_num
  exact add_pos_of_pos_of_nonneg h extra.nonneg

def ratio (i : Fin A.count) (a : space n × Plane) := weight s i a / denom s a

lemma ratio_range (i : Fin A.count) (a : space n × Plane) : ratio s i a ∈ Icc (0:ℝ) 1 := by
  have he : weight s i a ≤ total s a :=
    Finset.single_le_sum (f:=fun j => weight s j a)
      (fun j _ => weight_nonneg s j a) (Finset.mem_univ i)
  exact ⟨div_nonneg (weight_nonneg s i a) (denom_pos s a).le,(div_le_one (denom_pos s a)).mpr
    (he.trans (le_add_of_nonneg_right extra.nonneg))⟩

lemma smooth_ratio (i : Fin A.count) :
    ContDiff ℝ ∞ (fun a : space n × Plane => (↑(ratio s i a):ℂ)) := by
  have hf : ContDiff ℝ ∞ (total s) :=
    ContDiff.sum (f:=weight s) fun i _ => smooth_weight s i
  have hd : ContDiff ℝ ∞ (denom s) := hf.add (extra.contDiff.comp hf)
  exact Complex.ofRealCLM.contDiff.comp ((smooth_weight s i).div hd (fun a => (denom_pos s a).ne'))

def mask (z : space n) (i : Fin A.count) : FilterMask where
  f := fun x => ↑(ratio s i (z,x))
  measurable := ((smooth_ratio s i).comp (contDiff_const.prodMk contDiff_id)).continuous.aestronglyMeasurable
  bounded := ae_of_all _ fun x => by
    rw [Complex.norm_real,Real.norm_of_nonneg (ratio_range s i (z,x)).1]
    exact (ratio_range s i (z,x)).2

lemma mask_sum {z : space n} {x : Plane} (h : ∃ b ∈ s, b.val z x = 1) :
    ∑ i, (mask s z i).f x = 1 := by
  obtain ⟨b,hb,hh⟩ := h
  have hu : 1 ≤ total s (z,x) := by
    rw [total_eq,← hh]
    exact Finset.single_le_sum (f:=fun c : Node A => c.val z x) (fun c _ => c.nonneg) hb
  have he : extra.rOut ≤ dist (total s (z,x)) 0 := by
    rw [dist_zero_right,Real.norm_of_nonneg (total_nonneg s _)]
    exact hu
  change ∑ i, (↑(weight s i (z,x) / denom s (z,x)):ℂ) = 1
  rw [← Complex.ofReal_sum,← Finset.sum_div,show denom s (z,x) = total s (z,x) by
    unfold denom
    rw [extra.zero_of_le_dist he,add_zero]]
  exact (congrArg Complex.ofReal (div_self (zero_lt_one.trans_le hu).ne')).trans Complex.ofReal_one

lemma mask_congr {z : space n} {x y : Plane}
    (h : ∀ b ∈ s, b.val z x = b.val z y) (i : Fin A.count) :
    (mask s z i).f x = (mask s z i).f y := by
  have hw (j) : weight s j (z,x) = weight s j (z,y) := by
    unfold weight
    exact Finset.sum_congr rfl fun b hb => by simp only [h b hb]
  have ht : total s (z,x) = total s (z,y) := Finset.sum_congr rfl fun j _ => hw j
  change (↑(ratio s i (z,x)):ℂ) = ↑(ratio s i (z,y))
  unfold ratio denom
  rw [hw,ht]

lemma mask_support : ∀ᶠ z in 𝓝 (0:space n), ∀ i, tsupport (mask s z i).f ⊆
    Function.support (A.m i).f := by
  classical
  filter_upwards [(eventually_all_finset s).mpr (fun b _ => b.close)] with z hz i
  let t := s.filter (fun b => b.tag = i)
  let U := fun b : Node A => closedBall (b.c 0) (2*b.r)
  have hu : IsClosed (⋃ b ∈ t, U b) := t.finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closedBall)
  refine (closure_minimal (s:=Function.support (mask s z i).f) ?_ hu).trans ?_
  · intro x hx
    by_contra h
    have hw : weight s i (z,x) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      split
      · next he =>
        apply b.outside
        by_contra! hd
        exact h (mem_iUnion₂.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,he⟩,mem_closedBall.mpr
          (by linarith [dist_triangle x (b.c z) (b.c 0),hz b hb,b.pos])⟩)
      exact rfl
    apply hx
    change (↑(ratio s i (z,x)):ℂ) = 0
    rw [ratio,hw,zero_div,Complex.ofReal_zero]
  intro x hx
  obtain ⟨b,hb,hh⟩ := mem_iUnion₂.mp hx
  rw [← (Finset.mem_filter.mp hb).2]
  exact b.safe hh

end Polygon.Transfer.NormalForm.Sectors.FoldPartition

