import Polygon.OrbitHexWaveSommerfeldMergeAbsolute

/-! One smooth aperture can replace the exact band propagator under a
trace, with no restrictions on the two adjacent factors. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Filter Real Tail Transfer NormalForm.Cone

variable {C : Cutoff} {W : Slab} {t σ : ℝ}

lemma exact_diagonal (K : Body) (C : Cutoff) (h t : ℝ) (i : ℕ) :
    (U K t * band K C h) (basis K i) =
      (bandCoeff K C h i * frequency K t i) • basis K i := by
  change U K t (band K C h (basis K i)) = _
  rw [band_basis,map_smul,U_basis,smul_smul]

lemma exact_summable (K : Body) (C : Cutoff) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Summable (fun i => ‖bandCoeff K C h i * frequency K t i‖) := by
  obtain ⟨b,hb⟩ := C.band.compact.isCompact.bddAbove
  have ht := (tendsto_sqrt_atTop.comp (eigen_diverges K)).const_mul_atTop hh
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_gt_atTop b))
  refine summable_of_ne_finset_zero (s:=Finset.range N) (fun i hi => ?_)
  have hw : C.band.weight (h * speed K i) = 0 := by
    by_contra hne
    exact (hN i (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi))).not_ge
      (hb (subset_tsupport _ hne))
  simp [bandCoeff,Cutoff.chi,hw]

lemma exact_rapid (C : Cutoff) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, ∀ (h t : ℝ) (i : ℕ),
      ‖bandCoeff K C h i * frequency K t i‖ * (h * speed K i)^8 ≤ M := by
  have hf : HasCompactSupport (C.chi 3) := C.band.compact.mul_right
  have hr : Continuous (fun t : ℝ => t ^ ((↑(3:ℕ):ℝ)/2)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by positivity))
  have hc : Continuous (C.chi 3) := C.band.continuous.mul hr
  have hs : HasCompactSupport (fun x : ℝ => C.chi 3 x * x^8) := hf.mul_right
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuous (hc.mul (continuous_id.pow 8))
  refine ⟨M,(norm_nonneg _).trans (hm 0),fun K h t i => ?_⟩
  have hu := hm (h * speed K i)
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (h * speed K i)^8)] at hu
  rw [norm_mul,frequency,norm_phase,mul_one,bandCoeff,Complex.norm_real]
  exact hu

theorem smooth_exact_error (hc : Away C) (hw : W.Captures t) (hσ : 0 < σ) (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, σ ≤ spectralSlope K → ∀ h : ℝ, 0 < h → h ≤ 1 →
      Budget (M*h^q) (fun i => ‖bandCoeff K C h i * frequency K t i -
        smoothCoeff K W hc h t i‖) := by
  obtain ⟨A,hA,ha⟩ := rapid_smooth hw hc ((q+2)*2)
  obtain ⟨B,hB,hb⟩ := exact_rapid C
  obtain ⟨F,hF,hf⟩ := smooth_rapid W hc 8
  refine ⟨2 * (A + √(A * (B + F)) / σ^2),by positivity,fun K hK h hh hu => ?_⟩
  refine summation_error hσ hK hh q _ (fun _ => norm_nonneg _) hA (fun i => ?_) hu (fun i => ?_)
  · refine (scalar_bound (a:=fun j => bandCoeff K C h j * frequency K t j -
      smoothCoeff K W hc h t j) ?_ i).trans (ha K h hh)
    intro j
    rw [_root_.sub_apply,exact_diagonal,smooth_diagonal,sub_smul]
  · refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity :
      0 ≤ (h * speed K i)^8)).trans ?_
    rw [add_mul]
    exact add_le_add (hb K h t i) (hf K h t i hh hu)

theorem smooth_trace_absolute (hc : Away C) (hw : W.Captures t) (hσ : 0 < σ) (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, σ ≤ spectralSlope K → ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) (A B : Operators Ambient),
      ‖spatialTrace b (A * padded K (U K t * band K C h) * B) -
       spatialTrace b (A * padded K (smooth K W hc h t) * B)‖ ≤
         M * ‖A‖ * ‖B‖ * h^q := by
  obtain ⟨M,hM,hm⟩ := smooth_exact_error hc hw hσ q
  obtain ⟨_,_,hs⟩ := smooth_absolute W hc hσ
  refine ⟨M,hM,fun K hK h hh hu ι b A B => ?_⟩
  rw [show M * ‖A‖ * ‖B‖ * h^q = ‖A‖ * ‖B‖ * (M*h^q) by ring]
  exact action_gap b A B (exact_diagonal K C h t) (smooth_diagonal K W hc h t)
    (exact_summable K C hh t) (hs K hK h t hh hu).1 (hm K hK h hh hu)

end Polygon.Hexagon.Packet.Spectral.Window

