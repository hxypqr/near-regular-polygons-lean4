import Polygon.OrbitRouteMovingJets

/-! # Avoiding exact tangency to the propagation radius

After taking a finite subcover we may shrink all radii by one common
factor slightly below one. Then all the prescribed propagation radii
avoid the finite set of tangencies between pairs of closed balls. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.FoldPartition
open Filter Topology Metric Set OrbitMark OrbitFactor MeasureTheory
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff Classical
variable {n : ℕ} [NeZero n] {A : Layout n} {R : Body}

namespace Node

def shrink (b : Node A) (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) : Node A where
  tag := b.tag
  c := b.c
  smooth := b.smooth
  r := a*b.r
  pos := mul_pos ha.1 b.pos
  safe := (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left b.pos.le ha.2.le) zero_le_two)).trans b.safe
  walls := by
    filter_upwards [b.walls] with z hz i
    exact (hz i).imp_right (fun h => le_trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left b.pos.le ha.2.le) (by norm_num)) h)
  tips := by
    filter_upwards [b.tips] with z hz i
    exact (hz i).imp_right (fun h => le_trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left b.pos.le ha.2.le) (by norm_num)) h)

lemma avoid (b c : Node A) (t : ℝ) :
    ∀ᶠ a in 𝓝[<] (1:ℝ), dist (b.c 0) (c.c 0) ≠ t + a*b.r + a*c.r := by
  by_cases h : dist (b.c 0) (c.c 0) = t + 1*b.r + 1*c.r
  · filter_upwards [self_mem_nhdsWithin] with a ha
    change a < 1 at ha
    linarith [mul_lt_mul_of_pos_right ha b.pos,mul_lt_mul_of_pos_right ha c.pos]
  have hc : Continuous (fun a : ℝ => t + a*b.r + a*c.r) := by fun_prop
  filter_upwards [(hc.continuousAt.eventually
    (isClosed_singleton.isOpen_compl.mem_nhds
      (show t + 1*b.r + 1*c.r ∈ ({dist (b.c 0) (c.c 0)}:Set ℝ)ᶜ from Ne.symm h))).filter_mono
        (nhdsWithin_le_nhds (s:=Iio 1))] with a ha using Ne.symm ha

end Node

def NoTangent (s : Finset (Node A)) (t : ℝ) : Prop :=
  ∀ b ∈ s, ∀ c ∈ s, dist (b.c 0) (c.c 0) ≠ t + b.r + c.r

theorem safe_cover (hn : 3 ≤ n) (hR : Regular n R) (hs : A.Smooth)
    (hv : ∀ y ∈ interior (body hn hR 0).pts, ∑ i, (A.m i).f y = 1) (T : Finset ℝ) :
    ∃ s : Finset (Node A), (∀ t ∈ T, NoTangent s t) ∧
      ∃ U : Set Plane, IsOpen U ∧ (body hn hR 0).pts ⊆ U ∧
        ∀ᶠ z in 𝓝 (0:space n), ∀ x ∈ U, ∃ b ∈ s, b.val z x = 1 := by
  let K := body hn hR 0
  let V := fun b : Node A => ball (b.c 0) (b.r/8)
  have hc : K.pts ⊆ ⋃ b, V b := by
    intro x hx
    obtain ⟨b,rfl⟩ := node_at (Shear.Billiard.nearby hn hR).self_of_nhds hx hs hv
    exact mem_iUnion.mpr ⟨b,mem_ball_self (by have := b.pos;positivity)⟩
  obtain ⟨s,hu⟩ := K.compact.elim_finite_subcover V (fun _ => isOpen_ball) hc
  have ht : ∀ᶠ a in 𝓝[<] (1:ℝ), ∀ t ∈ T, ∀ b ∈ s, ∀ c ∈ s,
      dist (b.c 0) (c.c 0) ≠ t+a*b.r+a*c.r :=
    (eventually_all_finset T).mpr fun t _ => (eventually_all_finset s).mpr fun b _ =>
      (eventually_all_finset s).mpr fun c _ => b.avoid c t
  obtain ⟨a,ha,hb,hc'⟩ := ((show ∀ᶠ a in 𝓝[<] (1:ℝ), a < 1 from self_mem_nhdsWithin).and
    (((eventually_gt_nhds (show (3:ℝ)/4 < 1 by norm_num)).filter_mono nhdsWithin_le_nhds).and
      ht)).exists
  let f := fun b : Node A => b.shrink a ⟨by linarith,ha⟩
  refine ⟨s.image f,?_,⋃ b ∈ s, V b,isOpen_iUnion fun b => isOpen_iUnion fun _ =>
    (isOpen_ball : IsOpen (V b)),hu,?_⟩
  · intro t ht' b h₁ c h₂
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨c,hd',rfl⟩ := Finset.mem_image.mp h₂
    exact hc' t ht' b hb' c hd'
  filter_upwards [(eventually_all_finset s).mpr (fun b _ => b.close)] with z hz x hx
  obtain ⟨b,hb',hh⟩ := mem_iUnion₂.mp hx
  refine ⟨f b,Finset.mem_image_of_mem f hb',(f b).plateau ?_⟩
  change dist x (b.c z) ≤ a*b.r/2
  linarith [mem_ball.mp hh,hz b hb',dist_triangle x (b.c 0) (b.c z),dist_comm (b.c 0) (b.c z),
    mul_lt_mul_of_pos_right hb b.pos]

end Polygon.Transfer.NormalForm.Sectors.FoldPartition

