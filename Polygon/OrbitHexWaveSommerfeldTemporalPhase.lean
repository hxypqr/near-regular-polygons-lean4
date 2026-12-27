import Polygon.OrbitHexWaveSommerfeldTemporalAmplitude

/-! Along simultaneous translation of every frequency the phase slope
is exactly the sum of durations minus the prescribed travel time. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Temporal
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate
open scoped ContDiff

variable {ι : Type} [Fintype ι]

def oscillation (t : ℝ) (U Q : ι → ℝ) := ∑ i, Q i * (U i-t)

lemma oscillation_shift (t : ℝ) (U Q : ι → ℝ) (b : ℝ) :
    oscillation t U (fun i => Q i + b) =
      oscillation t U Q + b * ((∑ i, U i) - (Fintype.card ι : ℝ)*t) := by
  simp only [oscillation,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

lemma slope (t : ℝ) (U Q : ι → ℝ) (b : ℝ) :
    HasDerivAt (fun s => oscillation t U (fun i => Q i + s))
      ((∑ i, U i) - (Fintype.card ι : ℝ)*t) b := by
  simp_rw [oscillation_shift]
  simpa only [one_mul] using ((hasDerivAt_id' b).mul_const
    ((∑ i, U i) - (Fintype.card ι:ℝ)*t)).const_add (oscillation t U Q)

lemma phase_prod (t h : ℝ) (U Q : ι → ℝ) :
    (∏ i, phase (Q i / h * (U i-t))) = phase (oscillation t U Q / h) := by
  have he : oscillation t U Q / h = ∑ i, Q i/h*(U i-t) := by
    rw [oscillation,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [he,phase,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rfl

variable (W : Slab) (C : ι → Cutoff) (δ : ι → ℝ) (x y : ι → Plane)

def amplitude (h : ℝ) (U Q : ι → ℝ) :=
  ∏ i, coeff W (C i) (δ i) (x i) (y i) h (U i) (Q i)

lemma amplitude_smooth (hc : ∀ i, Away (C i)) (h : ℝ) (U : ι → ℝ) :
    ContDiff ℝ ∞ (amplitude W C δ x y h U) := by
  unfold amplitude
  refine contDiff_prod (fun i _ => ?_)
  exact (coeff_smooth W (hc i) _ _ _ _ _).comp (contDiff_apply ℝ ℝ i)

lemma amplitude_compact (h : ℝ) (U : ι → ℝ) :
    HasCompactSupport (amplitude W C δ x y h U) := by
  have hk : IsCompact (univ.pi (fun i => tsupport (C i).band.weight)) :=
    isCompact_univ_pi (fun i => (C i).band.compact.isCompact)
  refine HasCompactSupport.intro hk ?_
  intro Q hQ
  have he : ∃ i, Q i ∉ tsupport (C i).band.weight := by
    by_contra! hs
    exact hQ (fun i _ => hs i)
  obtain ⟨i,hi⟩ := he
  exact Finset.prod_eq_zero (Finset.mem_univ i) (coeff_support _ _ _ _ _ _ _ _ hi)

theorem response_prod (hc : ∀ i, Away (C i)) {h : ℝ} (hh : 0 < h) (t : ℝ) (U : ι → ℝ) :
    (∏ i, response W (hc i) (δ i) (x i) (y i) h t (U i)) =
      ∫ Q, amplitude W C δ x y h U Q * phase (oscillation t U Q/h) := by
  simp only [response_formula W _ _ _ _ hh,← phase_prod,amplitude,← Finset.prod_mul_distrib]
  exact (integral_fintype_prod_volume_eq_prod (E:=fun _ => ℝ)
    (fun i p => coeff W (C i) (δ i) (x i) (y i) h (U i) p *
      phase (p/h*(U i-t)))).symm

end Polygon.Hexagon.Packet.Spectral.Temporal
