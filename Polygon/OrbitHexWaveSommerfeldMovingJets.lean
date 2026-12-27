import Polygon.OrbitHexWaveSommerfeldMovingZoom

/-! Rapid decay of all physical space derivatives outside the moving tube. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


open Tail

lemma blown_bound (g : 𝓢(Plane, ℂ)) (hh : 0 < h) (hu : h ≤ 1) (ξ η : Plane) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (blown g h ξ η) 0‖ ≤
      ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ) * ‖ξ‖^j *
        ‖iteratedFDeriv ℝ (k-j) g η‖ := by
  have hg : ContDiff ℝ ∞ (fun u : Plane => g (η + √h • u)) :=
    (g.smooth ⊤).comp (by fun_prop : ContDiff ℝ ∞ (fun u : Plane => η + √h • u))
  refine (norm_iteratedFDeriv_mul_le (fixedPhase_smooth ξ) hg
    0 (n:=k) (WithTop.coe_le_coe.mpr le_top)).trans ?_
  refine Finset.sum_le_sum fun j _ => mul_le_mul
    (mul_le_mul_of_nonneg_left (fixedPhase_jets ξ j) (by positivity)) ?_
    (norm_nonneg _) (by positivity)
  rw [Annulus.norm_rescale (Real.sqrt_pos.mpr hh),smul_zero,add_zero]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (sqrt_nonneg h) (Real.sqrt_le_one.mpr hu))

lemma state_norm (g : 𝓢(Plane, ℂ)) (hh : 0 < h) (x ξ z : Plane) (k : ℕ) :
    h^k * ‖iteratedFDeriv ℝ k (state g h x ξ) z‖ =
      (√h)⁻¹ * ‖iteratedFDeriv ℝ k (blown g h ξ ((√h)⁻¹ • (z-x))) 0‖ := by
  have he := Annulus.norm_rescale hh (state g h x ξ) z 0 k
  rw [smul_zero,add_zero,state_zoom g hh,iteratedFDeriv_const_smul_apply
    ((blown_smooth g h ξ _).contDiffAt.of_le (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)),
    norm_smul,norm_mul,norm_phase,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (√h)⁻¹)] at he
  exact he.symm

theorem blown_tail (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane, ℂ))
    (m k : ℕ) {b : ℝ} (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ a : Frame r R, ∀ η : Plane,
      b*h^angleExponent m ≤ √h*‖η‖ →
      ‖iteratedFDeriv ℝ k (blown (a.envelope hr g) h a.ξ η) 0‖ ≤ M*h^q*weight η := by
  choose C hC hc using fun i => oriented_tail hr R g m i hb q
  let M := ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ) * |R|^j * C (k-j)
  refine ⟨M,Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hC _),
    fun h hh a η he => ?_⟩
  refine (blown_bound _ hh.1 hh.2 _ _ k).trans ?_
  unfold M
  rw [mul_assoc,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc _ (C _)]
  have hu := hc (k-j) h hh a (IsometryEquiv.refl Plane) η he
  rw [rotate_jets,IsometryEquiv.toRealLinearIsometryEquiv_apply] at hu
  simp only [show ∀ z, IsometryEquiv.refl Plane z = z from fun _ => rfl,sub_zero,mul_assoc] at hu
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (a.band.2.trans (le_abs_self _)) _) (by positivity)) hu (norm_nonneg _) (by positivity)

theorem state_jet_tail (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane, ℂ))
    (m k : ℕ) {b : ℝ} (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ a : Frame r R, ∀ x z : Plane,
      b*h^angleExponent m ≤ dist z x →
      ‖iteratedFDeriv ℝ k (state (a.envelope hr g) h x a.ξ) z‖ ≤ M*h^q*weight ((√h)⁻¹ • (z-x)) := by
  obtain ⟨M,hM,hm⟩ := blown_tail hr R g m k hb (1/2+(k:ℝ)+q)
  refine ⟨M,hM,fun h hh a x z he => ?_⟩
  have hs := Real.sqrt_pos.mpr hh.1
  have hu : b*h^angleExponent m ≤ √h*‖(√h)⁻¹ • (z-x)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (√h)⁻¹),
      mul_inv_cancel_left₀ hs.ne',←dist_eq_norm]
    exact he
  refine (mul_le_mul_iff_right₀ (pow_pos hh.1 k)).mp ?_
  rw [state_norm _ hh.1,inv_mul_le_iff₀ hs]
  refine (hm h hh a _ hu).trans ?_
  rw [Real.rpow_add hh.1,Real.rpow_add hh.1,Real.rpow_natCast,←Real.sqrt_eq_rpow]
  exact le_of_eq (by ring)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

