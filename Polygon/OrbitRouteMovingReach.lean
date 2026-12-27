import Polygon.OrbitRouteMovingRadii

/-! # Uniform reachability for the moving masks -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.FoldPartition
open Filter Topology Metric Set OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral
variable {n : ℕ} [NeZero n] {A : Layout n} {s : Finset (Node A)}
    {z : space n} {x : Plane} {i : Fin A.count} {t : ℝ}

lemma active_iff : (mask s z i).f x ≠ 0 ↔ ∃ b ∈ s, b.tag = i ∧ dist x (b.c z) < b.r := by
  constructor
  · intro h
    by_contra! he
    have hw : weight s i (z,x) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      split
      · next hi => exact b.outside (he b hb hi)
      exact rfl
    apply h
    change (↑(ratio s i (z,x)):ℂ) = 0
    rw [ratio,hw,zero_div,Complex.ofReal_zero]
  rintro ⟨b,hb,hi,hx⟩
  have hd : 0 < b.val z x := by
    apply b.radial.pos_of_mem_ball
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_lt_pow_left₀ hx dist_nonneg (by decide)
  have hw : 0 < weight s i (z,x) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f:=fun c : Node A => if c.tag = i then c.val z x else 0) (fun c _ => ?_) hb)
    · rwa [if_pos hi]
    split
    · exact c.nonneg
    exact le_rfl
  exact Complex.ofReal_ne_zero.mpr (div_pos hw (denom_pos s (z,x))).ne'

lemma join_balls {p q : Plane} {r u : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hu : 0 < u)
    (hd : dist p q < t+r+u) :
    ∃ x y : Plane, dist x p < r ∧ dist y q < u ∧ dist y x ≤ t := by
  let d := t+r+u
  have hd' : 0 < d := by unfold d; positivity
  let v := d⁻¹ • (q-p)
  have hv : ‖v‖ < 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,dist_comm,
      inv_mul_lt_iff₀ hd',mul_one]
    exact hd
  refine ⟨p+r • v,q-u • v,?_,?_,?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hv
  · rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg hu.le]
    exact mul_lt_of_lt_one_right hu hv
  have he : q-p = (t+r+u) • v := by
    exact (smul_inv_smul₀ hd'.ne' (q-p)).symm
  rw [dist_eq_norm,show q-u • v-(p+r • v) = t • v by
    calc
      _ = (q-p)-u • v-r • v := by abel
      _ = _ := by rw [he];module,
    norm_smul,Real.norm_of_nonneg ht]
  exact mul_le_of_le_one_right ht hv.le

lemma NoTangent.tolerance (hs : NoTangent s t) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ᶠ z in 𝓝 (0:space n), ∀ b ∈ s, ∀ c ∈ s,
      dist (b.c z) (c.c z) < t+b.r+c.r ∨ t+b.r+c.r+d < dist (b.c z) (c.c z) := by
  have hh : ∀ᶠ d in 𝓝 (0:ℝ), ∀ b ∈ s, ∀ c ∈ s, ∀ᶠ z in 𝓝 (0:space n),
      dist (b.c z) (c.c z) < t+b.r+c.r ∨ t+b.r+c.r+d < dist (b.c z) (c.c z) := by
    refine (eventually_all_finset s).mpr fun b hb =>
      (eventually_all_finset s).mpr fun c hc => ?_
    have hd := (b.smooth.continuous.dist c.smooth.continuous).continuousAt (x:=0)
    rcases (hs b hb c hc).lt_or_gt with h|h
    · exact Eventually.of_forall fun _ =>
        (hd.eventually (gt_mem_nhds h)).mono fun _ he => Or.inl he
    filter_upwards [eventually_lt_nhds (sub_pos.mpr h)] with d hd'
    exact (hd.eventually (lt_mem_nhds (show t+b.r+c.r+d < dist (b.c 0) (c.c 0) by
      linarith))).mono fun _ he => Or.inr he
  filter_upwards [hh] with d hd
  exact (eventually_all_finset s).mpr fun b hb => (eventually_all_finset s).mpr (hd b hb)

theorem NoTangent.reaches (hs : NoTangent s t) (ht : 0 ≤ t) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ᶠ z in 𝓝 (0:space n), ∀ i j,
      ¬ Gap (mask s z i) (mask s z j) (t+d) → Reach (mask s z i) (mask s z j) t := by
  filter_upwards [hs.tolerance] with d hd
  filter_upwards [hd] with z hz i j hij
  unfold Gap at hij
  push Not at hij
  obtain ⟨x,y,hx,hy,hxy⟩ := hij
  obtain ⟨b,hb,rfl,h₁⟩ := active_iff.mp hx
  obtain ⟨c,hc,rfl,h₂⟩ := active_iff.mp hy
  rcases hz b hb c hc with he|he
  · obtain ⟨x',y',hx',hy',hxy'⟩ := join_balls ht b.pos c.pos he
    exact ⟨x',subset_tsupport _ (active_iff.mpr ⟨b,hb,rfl,hx'⟩),
      y',subset_tsupport _ (active_iff.mpr ⟨c,hc,rfl,hy'⟩),hxy'⟩
  linarith [dist_triangle (b.c z) x (c.c z),dist_triangle x y (c.c z),dist_comm x y,
    dist_comm x (b.c z)]

end Polygon.Transfer.NormalForm.Sectors.FoldPartition

