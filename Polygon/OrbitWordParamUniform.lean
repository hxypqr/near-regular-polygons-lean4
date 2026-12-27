import Polygon.OrbitWordParamDensity
import Polygon.OrbitWordParamPropagation

/-! # Uniform estimates for the moving radial factors along compact arcs -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n : ℕ} [NeZero n] {D : Circuit n (m+1)}

lemma geometricLength_pos (D : Circuit n (m+1)) :
    0 < geometricLength (lengths D 0) :=
  prod_pos fun i _ => Real.sqrt_pos.mpr (D.length_pos i)

lemma uniform_small {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) {g : X → ℝ} (hd : DifferentiableAt ℝ g 0) (hg : 0 < g 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      g 0 / 2 ≤ g (h • t • x) ∧ ‖g (h • t • x) - g 0‖ ≤ B * √h := by
  obtain ⟨b,hb,hh⟩ := hd.hasFDerivAt.isBigO_sub.exists_pos
  have he : ∀ᶠ z in 𝓝 (0:X), g 0 / 2 < g z ∧ ‖g z - g 0‖ ≤ b * ‖z‖ := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (show g 0/2 < g 0 by linarith)),
      hh.bound] with z hz hz'
    exact ⟨hz, by simpa only [sub_zero] using hz'⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  have ht : Tendsto (fun h : ℝ => h * ‖x‖) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hi.mul_const ‖x‖
  refine ⟨b * ‖x‖,by positivity,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hr),self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hsmall hpos hu t ht
  change 0 < h at hpos
  have hm : ‖h • t • x‖ ≤ h * ‖x‖ := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hpos.le,Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) hpos.le
  have hz : h • t • x ∈ Metric.ball (0:X) r := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hm.trans_lt hsmall
  have hu' : h ≤ √h := by nlinarith [sq_sqrt hpos.le,sqrt_nonneg h]
  refine ⟨(hs hz).1.le,(hs hz).2.trans ?_⟩
  rw [mul_assoc,mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right hu' (norm_nonneg _))) hb.le

theorem geometricLength_uniform (hn : 3 ≤ n) (D : Circuit n (m+1)) (x : space n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      geometricLength (lengths D 0) / 2 ≤ geometricLength (lengths D (h • t • x)) ∧
      ‖geometricLength (lengths D (h • t • x)) - geometricLength (lengths D 0)‖ ≤ B * √h := by
  have hs : ContDiffAt ℝ 2 (fun z => geometricLength (lengths D z)) 0 := by
    exact contDiffAt_prod (f := fun i z => √((D.legs i).length z)) (t:=univ)
      (fun i _ => ((D.legs i).smooth hn).sqrt (D.length_pos i).ne')
  exact uniform_small x (hs.differentiableAt (by norm_num)) (geometricLength_pos D)

theorem radial_error (hn : 3 ≤ n) (D : Circuit n (m+1)) {C : Cutoff} (hc : Away C)
    (x : space n) (M : ℝ) :
    ∃ B : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ p, C.band.weight p ≠ 0 →
      let l := lengths D (h • t • x)
      ∀ (T s : Arms m), (∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) → ∀ (Y : Chart l T s p) (a : V m → ℂ),
        ‖radial l s • a 0 - (↑(angular D):ℂ)‖ ≤ M * √h →
          ∃ u, D.Cuts u ∧
            ‖transport Y.g Y.U a 0 - (↑(∑ η, D.principal u η p):ℂ)‖ ≤ B * √h := by
  obtain ⟨δ,hδ,hp⟩ := hc
  obtain ⟨b,_,hb⟩ := geometricLength_uniform hn D x
  let d := (geometricLength (lengths D 0)/2) * (√δ)^(m+1)
  have h₀ := geometricLength_pos D
  have hd : 0 < d := by unfold d;positivity
  let u := fun i => (D.legs i).length 0 / 2
  have hu : D.Cuts u := fun i => by
    have hi := D.length_pos i
    exact ⟨half_pos hi,half_lt_self hi⟩
  refine ⟨(M + |D.W| * b) / d,?_⟩
  filter_upwards [hb] with h hh t ht p hw
  dsimp only
  intro T s hs Y a ha
  have he := hp p hw
  have hb' : d ≤ geometricLength (lengths D (h • t • x)) * (√p)^(m+1) :=
    mul_le_mul (hh t ht).1 (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt he) _)
      (by positivity) ((half_pos h₀).le.trans (hh t ht).1)
  refine ⟨u,hu,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ d]
  refine (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)).trans
    ((Y.transport_error hu hs (hδ.trans_le he) a).trans ?_)
  rw [add_mul,mul_assoc |D.W|]
  exact add_le_add ha (mul_le_mul_of_nonneg_left (hh t ht).2 (abs_nonneg _))

end Polygon.Transfer.NormalForm
