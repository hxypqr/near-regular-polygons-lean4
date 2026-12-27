import Polygon.OrbitWordParamConeStable

/-! # A smooth partition on a common neighborhood of the moving domains -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Metric Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff

variable {N n : ℕ} [NeZero N] {R : Body}

theorem bumps (c : Fin n → Plane) {r : ℝ} (hr : 0 < r) :
    ∃ m : Fin n → FilterMask,
      (∀ i, (m i).InBall (c i) r) ∧
      (∀ i, ContDiff ℝ ∞ (m i).f ∧ HasCompactSupport (m i).f) ∧
      (∀ i x, ∃ y ∈ Set.Icc (0:ℝ) 1, (m i).f x = ↑y) ∧
      ∀ x, (∃ i, dist x (c i) ≤ r/2) → ∑ i, (m i).f x = 1 := by
  let b : ∀ i, ContDiffBump (c i) := fun i => ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f := fun x => ∑ i, b i x
  let extra : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let d := fun x => f x + extra (f x)
  have hf : ContDiff ℝ ∞ f :=
    ContDiff.sum (f:=fun i => (b i : Plane → ℝ)) fun i _ => (b i).contDiff
  have hd : ContDiff ℝ ∞ d := hf.add (extra.contDiff.comp hf)
  have h₀ (x) : 0 ≤ f x := Finset.sum_nonneg fun i _ => (b i).nonneg
  have h₁ (x) : 0 < d x := by
    unfold d
    rcases (h₀ x).eq_or_lt with h|h
    · rw [← h,extra.one_of_mem_closedBall (mem_closedBall_self extra.rIn_pos.le)]
      norm_num
    exact add_pos_of_pos_of_nonneg h extra.nonneg
  let a := fun i x => b i x / d x
  have ha (i x) : a i x ∈ Set.Icc (0:ℝ) 1 := by
    have he : b i x ≤ f x :=
      Finset.single_le_sum (f:=fun j => b j x) (fun j _ => (b j).nonneg) (Finset.mem_univ i)
    exact ⟨div_nonneg (b i).nonneg (h₁ x).le,(div_le_one (h₁ x)).mpr
      (he.trans (le_add_of_nonneg_right extra.nonneg))⟩
  have hs (i) : ContDiff ℝ ∞ (fun x => (↑(a i x):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((b i).contDiff.div hd (fun x => (h₁ x).ne'))
  let m : Fin n → FilterMask := fun i =>
    ⟨fun x => ↑(a i x),(hs i).continuous.aestronglyMeasurable,
      ae_of_all _ fun x => by
        rw [Complex.norm_real,Real.norm_of_nonneg (ha i x).1]
        exact (ha i x).2⟩
  have hm (i x) (hx : r ≤ dist x (c i)) : (m i).f x = 0 := by
    change (↑(b i x / d x):ℂ) = 0
    rw [(b i).zero_of_le_dist hx,zero_div,Complex.ofReal_zero]
  refine ⟨m,fun i => ae_of_all _ (fun x hx => hm i x hx.le),?_,
    fun i x => ⟨a i x,ha i x,rfl⟩,?_⟩
  · intro i
    refine ⟨hs i,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c i) r) ?_⟩
    intro x hx
    exact mem_closedBall.mpr (le_of_not_gt fun he => hx (hm i x he.le))
  rintro x ⟨i,hi⟩
  have hu : 1 ≤ f x := by
    have he : b i x ≤ f x :=
      Finset.single_le_sum (f:=fun j => b j x) (fun j _ => (b j).nonneg) (Finset.mem_univ i)
    rwa [(b i).one_of_mem_closedBall (mem_closedBall.mpr hi)] at he
  have he : extra.rOut ≤ dist (f x) 0 := by
    rw [dist_zero_right,Real.norm_of_nonneg (h₀ x)]
    exact hu
  change ∑ i, (↑(b i x / d x):ℂ) = 1
  rw [← Complex.ofReal_sum,← Finset.sum_div,show d x = f x by
    rw [show d x = f x + extra (f x) from rfl,extra.zero_of_le_dist he,add_zero]]
  exact (congrArg Complex.ofReal (div_self (zero_lt_one.trans_le hu).ne')).trans Complex.ofReal_one

theorem smooth_masks (hn : 3 ≤ N) (hR : Regular N R) {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (c : Fin n → Plane) (m : Fin n → FilterMask),
      (∀ i, c i ∈ interior (body hn hR 0).pts) ∧ (∀ i, (m i).InBall (c i) r) ∧
      (∀ i, ContDiff ℝ ∞ (m i).f ∧ HasCompactSupport (m i).f) ∧
      (∀ i x, ∃ y ∈ Set.Icc (0:ℝ) 1, (m i).f x = ↑y) ∧
      ∀ᶠ p in 𝓝 (0 : space N), ∀ x ∈ (body hn hR p).pts,
        ∑ i, (m i).f x = 1 := by
  let K := body hn hR 0
  let U := fun y : interior K.pts => ball y.val (r/2)
  have hc : K.pts ⊆ ⋃ y, U y := by
    intro x hx
    have hc : x ∈ closure (interior K.pts) := by
      rw [K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside]
      exact subset_closure hx
    obtain ⟨y,hy,hu⟩ := Metric.mem_closure_iff.mp hc (r/2) (half_pos hr)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball.mpr hu⟩
  obtain ⟨s,hs⟩ := K.compact.elim_finite_subcover U (fun _ => isOpen_ball) hc
  let e := (Fintype.equivFin (↥s)).symm
  let c := fun i => (e i).val.val
  obtain ⟨m,hm,hs',hp,h₁⟩ := bumps c hr
  refine ⟨_,c,m,fun i => (e i).val.property,hm,hs',hp,?_⟩
  have ht := contained hn hR (S:=⋃ y ∈ s, U y) (isOpen_iUnion fun y => isOpen_iUnion fun _ =>
    (isOpen_ball : IsOpen (U y))) hs
  filter_upwards [ht] with p h x hx
  obtain ⟨y,hy,hu⟩ := mem_iUnion₂.mp (h hx)
  obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
  exact h₁ x ⟨i,by unfold c; rw [hi]; exact (mem_ball.mp hu).le⟩

end Polygon.Transfer.NormalForm.Sectors
