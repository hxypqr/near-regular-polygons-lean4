import Polygon.OrbitWordParamConeMargins

/-! # Interior sampling and a common spatial taper across a compact set of cuts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan Tail.Fan.OrientedHull OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {n m : ℕ} [NeZero n] (D : Circuit n (m+1))

/-- Each unfolded direction must point through both adjacent open half planes.
The sign condition is imposed at the single reference polygon. -/
def inward : Prop :=
  ∀ i j, j = wall D i ∨ j = wall D i + 1 →
    line (displaced (0:space n)) j (incoming (D.legs (i-1))) < 0 ∧
    line (displaced (0:space n)) j (outgoing (D.legs i)) < 0

theorem reference (hn : 3 ≤ n) (hd : inward D) {s : Arms m} (hs : D.Cuts s)
    (i : Fin (m+1)) (j : Fin n) (hj : j = wall D i ∨ j = wall D i + 1) :
    line (displaced (0:space n)) j (backPoint D 0 (atSite D (0,s)) i) < 1 ∧
    line (displaced (0:space n)) j (atSite D (0,s) i) < 1 := by
  have h := (oriented_hulls hn).self_of_nhds
  have he : line (displaced (0:space n)) j (point (D.legs i).start 0) = 1 := by
    have he : point (D.legs i).start 0 = displaced 0 (wall D i+1) := by
      rw [wall,sub_add_cancel]
      rfl
    rw [he]
    rcases hj with rfl|rfl
    · exact (h.ends _).2
    exact (h.ends _).1
  obtain ⟨ha,hb⟩ := hd i j hj
  have hq : atSite D (0,s) = Cone.sites D 0 s 0 := by
    change Cone.sites D 0 (Cone.shiftCut D 0 s) 0 = _
    rw [Cone.shiftCut_zero]
  have ha' : 0 < 1 - s (i-1)/(D.legs (i-1)).length 0 :=
    sub_pos.mpr ((div_lt_one (D.length_pos _)).mpr (hs _).2)
  have hb' : 0 < s i / ‖Cone.departRay (D.legs i) 0‖ := div_pos (hs i).1 (D.length_pos i)
  have hp := congrArg (line (displaced (0:space n)) j) (Cone.source_eq D 0 s 0 i)
  have hq' := congrArg (line (displaced (0:space n)) j) (Cone.target_eq D 0 s 0 i)
  simp only [cuts_zero,heights_zero,Pi.zero_apply,Cone.reverseOffset_axis,
    Cone.sampleOffset,zero_div,zero_smul,add_zero,map_smul,smul_eq_mul] at hp hq'
  rw [hq]
  constructor
  · rw [← he,← sub_neg,← map_sub]
    exact hp.trans_lt (mul_neg_of_pos_of_neg ha' ha)
  · rw [← he,← sub_neg,← map_sub]
    exact hq'.trans_lt (mul_neg_of_pos_of_neg hb' hb)

private lemma local_interior (hn : 3 ≤ n) (s : Arms m) (i : Fin n)
    {f : Vars n m → Plane} (hf : ContinuousAt f (0,s))
    (h : ∀ j, j = i ∨ j = i+1 → line (displaced (0:space n)) j (f (0,s)) < 1) :
    ∀ᶠ w in 𝓝 ((0,s) : Vars n m), f w ∈ interior (sector (displaced w.1.1) i).pts := by
  filter_upwards [in_cone hn s hf i (h i (.inl rfl)),in_cone hn s hf (i+1) (h _ (.inr rfl))]
    with w ha hb
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(line (displaced w.1.1) i).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds ha),
    (line (displaced w.1.1) (i+1)).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds hb)] with y hy hy' using ⟨hy.le,hy'.le⟩

theorem near_sites (hn : 3 ≤ n) (hd : inward D) {s : Arms m} (hs : D.Cuts s) :
    ∀ᶠ w in 𝓝 ((0,s) : Vars n m), internal D w.1.1 (atSite D w) := by
  apply eventually_all.mpr
  intro i
  exact (local_interior hn s (wall D i) (backward_cont hn D s i)
    (fun j hj => (reference D hn hd hs i j hj).1)).and
    (local_interior hn s (wall D i) (atSite_cont hn D s i)
      (fun j hj => (reference D hn hd hs i j hj).2))

theorem uniform_sites (hn : 3 ≤ n) (hd : inward D) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ w in 𝓝 (0 : space n × V m), ∀ s ∈ Set.Icc (fun _ => a) (fun i => lengths D 0 i-a),
      internal D w.1 (atSite D (w,s)) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  exact near_sites D hn hd (s:=s) fun i =>
    ⟨ha.trans_le (hs.1 i),(hs.2 i).trans_lt (sub_lt_self _ ha)⟩

theorem taper (hn : 3 ≤ n) (hd : inward D) {a : ℝ} (ha : 0 < a) :
    ∃ b : V m → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ᶠ x in 𝓝 0, b x = 1) ∧
      ∀ᶠ z in 𝓝 (0 : space n), ∀ s ∈ Set.Icc (fun _ => a) (fun i => lengths D 0 i-a),
        ∀ x, b x ≠ 0 → internal D z (atSite D ((z,x),s)) := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp (uniform_sites D hn hd ha)
  let b : ContDiffBump (0:V m) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x => ↑(b x),Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero,?_,?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds _ b.rIn_pos] with x hx
    rw [b.one_of_mem_closedBall hx,Complex.ofReal_one]
  filter_upwards [Metric.ball_mem_nhds _ hr] with z hz s hs x hx
  have hx' : dist x 0 < r := by
    by_contra! hu
    exact hx (by rw [b.zero_of_le_dist hu,Complex.ofReal_zero])
  exact he (z,x) (by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨Metric.mem_ball.mp hz,hx'⟩) s hs

end Polygon.Transfer.NormalForm.Sectors
