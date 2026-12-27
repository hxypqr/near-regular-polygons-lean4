import Polygon.OrbitHexWindowExactRegroup

/-! # Integrating a local basepoint factor and a uniform frequency error -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {l : Fin (S.degree+1) → Beam.Image}
    {x : space 6} {k : ℕ}

theorem weighted_image_error {L h B : ℝ} {F : ℝ → ℝ → ℂ} {w : ℝ → ℝ}
    {D : Circuit 6 3} {v : ℝ} (hL : 0 < L) (hw : IntegrableOn w (Icc 0 L))
    (ha : Admissible L F)
    (he : ∀ᵐ t ∂volume.restrict (Icc 0 L), ∀ᵐ p : ℝ,
      ‖F t p - w t • leadingDensity D C h v p‖ ≤ |C.chi 3 p| * B) :
    ‖average L F - (∫ t in Icc 0 L, w t) • stationaryTerm 2 h (D.W • profile C v)‖ ≤
      L * ((∫ p, |C.chi 3 p|) * B) := by
  let b := ∫ p, leadingDensity D C h v p
  have hb : b = stationaryTerm 2 h (D.W • profile C v) := leadingDensity_value D C h v
  rw [average,← hb,←integral_smul_const,← integral_sub ha.1 (hw.smul_const b)]
  have hg : Integrable (fun p => |C.chi 3 p| * B) := (chi_integrable 2 C).abs.mul_const B
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (s:=Icc 0 L) (C:=∫ p, |C.chi 3 p| * B) measure_Icc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc,he] with t ht he'
    unfold b
    have hi : Integrable (fun p => w t • leadingDensity D C h v p) :=
      (leadingDensity_integrable D C h v).smul (w t)
    rw [←integral_smul,← integral_sub (ha.2 _ ht) hi]
    exact norm_integral_le_of_norm_le hg he'
  rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero,smul_eq_mul,integral_mul_const]

def ImageDensity (j : Fin 12) (i : Fin 48) (C : Cutoff) (x : space 6)
    (w : ℝ → ℝ) (f : ℝ → ℝ → ℂ) :=
  let M := Hexagon.Physical.family (trials_pos j)
  let D := M.circuits i
  ∃ B : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∃ F : ℝ → ℝ → ℂ,
    Admissible M.L F ∧ f h s = average M.L F ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 M.L), ∀ᵐ p : ℝ,
      ‖F t p - w t • leadingDensity D C h (flightShift D M.L h (s • x)) p‖ ≤
        |C.chi 3 p| * (B*h^(target 3))

theorem ImageDensity.rate {i : Fin 48} {w : ℝ → ℝ} {f : ℝ → ℝ → ℂ}
    (hw : IntegrableOn w (Icc 0 (baseLength (trials j)))) (hf : ImageDensity j i C x w f) :
    Rate (target 3) (fun h s => f h s -
      (∫ t in Icc 0 (baseLength (trials j)), w t) • hexDensity j C x i h s) := by
  let M := Hexagon.Physical.family (trials_pos j)
  obtain ⟨B,hB⟩ := hf
  refine ⟨M.L * ((∫ p, |C.chi 3 p|) * B),?_⟩
  filter_upwards [hB] with h hh s hs
  obtain ⟨F,ha,he,hu⟩ := hh s hs
  rw [he]
  rw [mul_assoc,mul_assoc]
  exact weighted_image_error M.pos hw ha hu

end Polygon.Transfer.NormalForm.Sectors

