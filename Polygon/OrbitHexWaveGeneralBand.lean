import Polygon.OrbitHexWaveActual

/-! Converting an arbitrary number of strict diffractions to the
standardized cutoff for the spectral calculation. -/
noncomputable section
namespace Polygon.Transfer.RealBand
open Real Filter Topology Finset OrbitMark Hexagon.Packet
open scoped ContDiff

lemma reweight {r : ℕ} (hr : 3 ≤ r) {C : Cutoff} (hc : Away C) :
    ∃ b : Cutoff, Away b ∧ ∀ ρ, b.chi 3 ρ = C.chi r ρ := by
  let d := (r:ℝ)/2 - 3/2
  have hd : 0 ≤ d := by unfold d; linarith [show (3:ℝ) ≤ r by exact_mod_cast hr]
  let f := fun ρ => C.band.weight ρ * ρ^d
  have hm {ρ} (h : f ρ ≠ 0) : C.band.weight ρ ≠ 0 :=
    fun hz => h (by simp [f,hz])
  have hs (ρ) (hρ : 0 < ρ) : ContDiffAt ℝ ∞ f ρ :=
    (C.smooth ρ hρ).mul (contDiffAt_id.rpow (g:=fun _ => d) contDiffAt_const hρ.ne')
  let b : Cutoff := {
    band := {
      weight := f
      continuous := C.band.continuous.mul (continuous_id.rpow_const (fun _ => Or.inr hd))
      compact := C.band.compact.mul_right
      nonneg := by
        intro ρ
        by_cases h : f ρ = 0
        · exact h.ge
        exact mul_nonneg (C.band.nonneg ρ)
          (Real.rpow_nonneg (C.band.positive_freq ρ (hm h)).le _)
      positive_freq := fun ρ h => C.band.positive_freq ρ (hm h)
      nonzero := by
        obtain ⟨ρ,hρ⟩ := C.band.nonzero
        exact ⟨ρ,mul_ne_zero hρ (Real.rpow_pos_of_pos (C.band.positive_freq ρ hρ) _).ne'⟩ }
    smooth := hs }
  obtain ⟨δ,hδ,hc⟩ := hc
  refine ⟨b,⟨δ,hδ,fun ρ h => hc ρ (hm h)⟩,?_⟩
  intro ρ
  change C.band.weight ρ * ρ^d * ρ ^ ((↑(3:ℕ):ℝ)/2) =
    C.band.weight ρ * ρ ^ ((r:ℝ)/2)
  by_cases hρ : C.band.weight ρ = 0
  · simp [hρ]
  rw [mul_assoc,← Real.rpow_add (C.band.positive_freq ρ hρ)]
  norm_num [d]

theorem loss_project (r : ℕ) {T : ℝ → ℝ → ℂ} (hT : Loss6 T) (p : ℂ →L[ℝ] ℝ) :
    Wave.Loss (5+(r:ℝ)/2)
      (fun h s => h ^ (1-(r:ℝ)/2) * p (T h s)) := by
  intro m
  obtain ⟨A,hA⟩ := hT m
  refine ⟨‖p‖*A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h ha hh
  change 0 < h at hh
  let P : ℂ →L[ℝ] ℝ := h ^ (1-(r:ℝ)/2) • p
  change ContDiffOn ℝ _ (P ∘ T h) _ ∧ ∀ s ∈ _, ‖iteratedDerivWithin _ (P ∘ T h) _ s‖ ≤ _
  rw [← Nat.cast_succ]
  refine ⟨P.contDiff.comp_contDiffOn ha.1,fun s hs => ?_⟩
  have hw := P.norm_iteratedFDerivWithin_comp_left (ha.1 s hs)
    (uniqueDiffOn_Icc zero_lt_one) hs (le_refl (↑(m+1:ℕ) : WithTop ℕ∞))
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at hw
  refine hw.trans ((mul_le_mul_of_nonneg_left (ha.2 s hs) (norm_nonneg P)).trans ?_)
  rw [show ‖P‖ = h ^ (1-(r:ℝ)/2) * ‖p‖ by
        unfold P; rw [norm_smul,Real.norm_of_nonneg (by positivity)],
    show -(5+(r:ℝ)/2) = (1-r/2) + -(6:ℝ) by ring,Real.rpow_add hh]
  exact le_of_eq (by ring)

variable {n : ℕ} [NeZero n] {R : Body} (hn : 3 ≤ n) (hR : Regular n R) (C : Cutoff) (L : ℝ)

def sum3 (h : ℝ) (x : space n) :=
  ∑' j, kernel C L h (roots hn hR j (h • x))

lemma summable3 {h : ℝ} (hh : 0 < h) (x : space n) :
    Summable fun j => kernel C L h (roots hn hR j (h • x)) := by
  obtain ⟨b,hb⟩ := C.band.compact.isCompact.bddAbove
  have ht := (tendsto_sqrt_atTop.comp (eigen_diverges
    (OrbitFactor.body hn hR (h • x)))).const_mul_atTop hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop b))
  apply summable_of_ne_finset_zero (s := range N)
  intro j hj
  have hw : C.band.weight (h * √(roots hn hR j (h • x))) = 0 := by
    by_contra hn'
    exact (hN j (le_of_not_gt (mt mem_range.mpr hj))).not_ge (hb (subset_tsupport _ hn'))
  rw [kernel,Cutoff.chi,hw,zero_mul,zero_smul]


def channel (r d : ℕ) (L : ℝ) : ℂ →L[ℝ] ℝ :=
  normalize r L • observe (correction r - d*(π/2))

lemma to_band (b : Cutoff) (r d : ℕ) (hb : ∀ ρ, b.chi 3 ρ = C.chi r ρ)
    {h : ℝ} (hh : 0 < h) (x : space n) :
    C.trace hn hR r d L (normalize r L) (correction r) h x =
      h ^ (1-(r:ℝ)/2) * channel r d L (sum3 hn hR b L h x) := by
  unfold sum3 Cutoff.trace
  rw [ContinuousLinearMap.map_tsum _ (summable3 hn hR b L hh x),← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [kernel,hb,channel,_root_.smul_apply,map_smul,smul_eq_mul,
    smul_eq_mul,observe_phase,Cutoff.multiplier]
  rw [← add_sub_assoc]
  ring

end Polygon.Transfer.RealBand
