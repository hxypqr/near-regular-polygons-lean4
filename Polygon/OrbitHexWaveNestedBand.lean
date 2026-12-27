import Polygon.OrbitHexWaveCosineIdentity

/-! A larger positive-frequency cutoff equal to one on the support of
the original test. This cutoff will be inserted before spatial slicing,
so no commutator with spatial masks is required. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology Transfer Tail
open scoped ContDiff

variable {C D : Cutoff}

structure Surrounds (D C : Cutoff) : Prop where
  away : Away D
  plateau : ∀ x, C.band.weight x ≠ 0 → D.chi 3 x = 1
  bound : ∀ x, ‖D.chi 3 x‖ ≤ 1

theorem surrounds (h : Away C) : ∃ D, Surrounds D C := by
  obtain ⟨δ,hδ,hlo⟩ := h
  obtain ⟨M,hi⟩ := C.band.compact.isCompact.bddAbove
  obtain ⟨r,hr⟩ := C.band.nonzero
  have hu (x : ℝ) (hx : C.band.weight x ≠ 0) : x ≤ M := hi (subset_tsupport _ hx)
  have hm := (hlo r hr).trans (hu r hr)
  let b : ContDiffBump M := ⟨M-δ/2,M-δ/4,by linarith,by linarith⟩
  have he (x : ℝ) (hx : C.band.weight x ≠ 0) : b x = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(M-δ/2) ≤ x-M ∧ x-M ≤ M-δ/2
    constructor <;> linarith [hu x hx,hlo x hx]
  have hz (x : ℝ) (hx : x < δ/4) : b x = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    exact (show M-δ/4 ≤ -(x-M) by linarith).trans (neg_le_abs _)
  let w := fun x => b x / x ^ ((↑(3:ℕ):ℝ)/2)
  have hn (x : ℝ) (hx : w x ≠ 0) : δ/4 ≤ x := by
    by_contra! ht
    exact hx (by simp [w,hz x ht])
  have hp (x : ℝ) (hx : w x ≠ 0) : 0 < x :=
    lt_of_lt_of_le (by positivity) (hn x hx)
  have hs (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ ∞ w x :=
    b.contDiff.contDiffAt.div (contDiffAt_id.rpow
      (contDiffAt_const (c:=(↑(3:ℕ):ℝ)/2)) hx.ne') (Real.rpow_pos_of_pos hx _).ne'
  have hc : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : 0 < x
    · exact (hs _ hx).continuousAt
    refine (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (show x < δ/4 by linarith)] with y hy
    simp [w,hz y hy]
  have hk : HasCompactSupport w :=
    HasCompactSupport.intro b.hasCompactSupport.isCompact fun x hx => by
      simp [w,image_eq_zero_of_notMem_tsupport hx]
  have hw (x : ℝ) : 0 ≤ w x := by
    by_cases hx : w x = 0
    · exact hx.ge
    exact div_nonneg b.nonneg (Real.rpow_pos_of_pos (hp _ hx) _).le
  have hr' : w r ≠ 0 := by
    have hu' := hδ.trans_le (hlo r hr)
    exact div_ne_zero (he r hr ▸ one_ne_zero) (Real.rpow_pos_of_pos hu' _).ne'
  let D : Cutoff := ⟨⟨w,hc,hk,hw,hp,r,hr'⟩,hs⟩
  have hb (x : ℝ) : D.chi 3 x = b x := by
    change b x / x ^ ((↑(3:ℕ):ℝ)/2) * _ = b x
    by_cases hx : 0 < x
    · exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne'
    simp [hz x (by linarith)]
  refine ⟨D,⟨δ/4,by positivity,hn⟩,fun x hx => (hb x).trans (he x hx),fun x => ?_⟩
  rw [hb,norm_of_nonneg b.nonneg]
  exact b.le_one

variable (K : Body)

lemma Surrounds.contracts (H : Surrounds D C) (h : ℝ) : ‖band K D h‖ ≤ 1 :=
  diagonal_norm (basis K) _ zero_le_one fun i =>
    ⟨_,band_basis K D h i,by rw [bandCoeff,Complex.norm_real]; exact H.bound _⟩

lemma Surrounds.absorb (H : Surrounds D C) (h : ℝ) :
    band K D h * band K C h = band K C h := by
  apply ext_basis
  intro i
  change band K D h (band K C h (basis K i)) = _
  rw [band_basis,map_smul,band_basis,bandCoeff,bandCoeff]
  by_cases hi : C.band.weight (h*speed K i) = 0
  · simp [Cutoff.chi,hi]
  · rw [H.plateau _ hi,Complex.ofReal_one,one_smul]

lemma band_commute (C : Cutoff) (h t : ℝ) :
    band K C h * U K t = U K t * band K C h := by
  apply ext_basis
  intro i
  change band K C h (U K t (basis K i)) = U K t (band K C h (basis K i))
  rw [U_basis,map_smul,band_basis,map_smul,U_basis,smul_comm]

end Polygon.Hexagon.Packet.Spectral
