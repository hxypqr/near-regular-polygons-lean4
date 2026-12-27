import Polygon.OrbitHexWaveCompress

/-! A compactly supported positive-frequency test is an ordinary smooth
amplitude and phase in the compactified spectral variable. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Metric Transfer
open scoped ContDiff

def Away (C : Cutoff) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ρ, C.band.weight ρ ≠ 0 → δ ≤ ρ

def freq (t : ℝ) := √(t⁻¹ - 1)

lemma freq_compress {h y : ℝ} (hh : 0 < h) (_hy : 0 < y) :
    freq (compress h y) = h * √y := by
  rw [freq,compress,inv_inv,add_sub_cancel_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hh.le]

lemma freq_pos {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < freq t ∧ ContDiffAt ℝ ∞ freq t := by
  have hp : 0 < t⁻¹ - 1 := sub_pos.mpr (one_lt_inv₀ ht.1 |>.mpr ht.2)
  exact ⟨sqrt_pos.mpr hp,(Real.contDiffAt_sqrt hp.ne').comp t
    ((contDiffAt_id.inv ht.1.ne').sub contDiffAt_const)⟩

variable {C : Cutoff}

lemma Away.interior (hc : Away C) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ ∀ t, C.band.weight (freq t) ≠ 0 → dist t (1/2) < r := by
  obtain ⟨δ,hδ,hd⟩ := hc
  obtain ⟨M,hM⟩ := C.band.compact.isCompact.bddAbove
  let a : ℝ := (1+M^2)⁻¹
  let b : ℝ := (1+δ^2)⁻¹
  have ha : 0 < a := by unfold a;positivity
  have hb : b < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))
  obtain ⟨r,hr,hr'⟩ := exists_between (show max 0 (max (1/2-a) (b-1/2)) < 1/2 by
    rw [max_lt_iff,max_lt_iff]; constructor <;> [norm_num;constructor <;> linarith])
  obtain ⟨hp,hq⟩ := max_lt_iff.mp hr
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hq
  refine ⟨r,hp,hr',fun t ht => ?_⟩
  have hl := hd _ ht
  have hu := hM (subset_tsupport _ ht)
  have hn := hδ.trans_le hl
  change freq t ≤ M at hu
  have ht' : 0 < t⁻¹ - 1 := Real.sqrt_pos.mp (hδ.trans_le hl)
  have he : t = (1+freq t ^ 2)⁻¹ := by
    rw [freq,sq_sqrt ht'.le,add_sub_cancel,inv_inv]
  have hta : a ≤ t := by
    unfold a
    rw [he]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    gcongr
  have htb : t ≤ b := by
    unfold b
    rw [he]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    gcongr
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

def amp (C : Cutoff) (t : ℝ) : ℂ := ↑(C.chi 3 (freq t) / t^2)

theorem Away.envelope (hc : Away C) (L : ℝ) : Nonempty (Envelope C L) := by
  obtain ⟨r,hr,hq,hc⟩ := hc.interior
  obtain ⟨r',hr',hs⟩ := exists_between hq
  let B : ContDiffBump ((1:ℝ)/2) := ⟨r,r',hr,hr'⟩
  let p := fun t : ℝ => B t * (-L * freq t)
  have hz (t : ℝ) (ht : t ∉ Set.Ioo (0:ℝ) 1) :
      amp C =ᶠ[𝓝 t] 0 ∧ p =ᶠ[𝓝 t] 0 := by
    have hd : r' < dist t (1/2) := by
      rw [Real.dist_eq]
      apply hs.trans_le
      by_cases h : t ≤ 0
      · exact le_trans (by linarith) (neg_le_abs _)
      · have : 1 ≤ t := le_of_not_gt (fun h' => ht ⟨lt_of_not_ge h,h'⟩)
        exact le_trans (by linarith) (le_abs_self _)
    have hv : ∀ᶠ u in 𝓝 t, r' < dist u (1/2) :=
      (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hd)
    constructor
    · filter_upwards [hv] with u hu
      have hw : C.band.weight (freq u) = 0 := by
        by_contra hw
        exact (hc _ hw).not_ge (hr'.trans hu).le
      simp [amp,Cutoff.chi,hw]
    · filter_upwards [hv] with u hu
      simp [p,B.zero_of_le_dist hu.le]
  have ha : ContDiff ℝ ∞ (amp C) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t ∈ Set.Ioo (0:ℝ) 1
    · obtain ⟨hp,hf⟩ := freq_pos ht
      have hχ := ((C.smooth _ hp).comp t hf).mul
        (hf.rpow (g:=fun _ => (↑(3:ℕ):ℝ)/2) contDiffAt_const hp.ne')
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp t
        (hχ.div (contDiffAt_id.pow 2) (pow_ne_zero _ ht.1.ne'))
    · exact contDiffAt_const.congr_of_eventuallyEq (hz t ht).1
  have hphase : ContDiff ℝ ∞ p := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t ∈ Set.Ioo (0:ℝ) 1
    · exact B.contDiff.contDiffAt.mul (contDiffAt_const.mul (freq_pos ht).2)
    · exact contDiffAt_const.congr_of_eventuallyEq (hz t ht).2
  refine ⟨amp C,p,⟨ha,(hz 0 (by simp)).1,(hz 1 (by simp)).1⟩,hphase,?_⟩
  intro h hh y hy
  have hv := (compress_mem hh hy).1
  rw [kernel,signal,amp,Complex.real_smul,Complex.real_smul,
    Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
      (pow_ne_zero 2 hv.ne'))]
  by_cases hw : C.band.weight (freq (compress h y)) = 0
  · rw [← freq_compress hh hy]
    simp [Cutoff.chi,hw]
  have hb : B (compress h y) = 1 := B.one_of_mem_closedBall (hc _ hw).le
  unfold p
  rw [hb,one_mul,freq_compress hh hy]
  congr 2
  field_simp

end Polygon.Hexagon.Packet
