import Polygon.OrbitHexWaveHS

/-! Holomorphy of the mode trace by inversion, multiplication,
operator exponential and the continuous bilinear trace pairing. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Tail ContinuousLinearMap
open scoped InnerProductSpace NNReal ComplexConjugate

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Real

theorem waveTrace_diff (R : Body) (b : HilbertBasis ℕ ℂ F)
    {e : ℕ → E} (he : Orthonormal ℂ e) (J : F →L[ℂ] E)
    {A : ℂ → Operators F} {B : ℂ → Operators E} (h : ℝ) (k : ℤ) {z : ℂ}
    (ha : DifferentiableAt ℂ A z) (hb : DifferentiableAt ℂ B z)
    (hu : IsUnit (pencil J (A z) (B z) h)) :
    DifferentiableAt ℂ (fun w => waveTrace R b he J (A w) (B w) h k) z := by
  let c := (↑((h^2)⁻¹:ℝ):ℂ)
  let r := (↑(π * (k:ℝ)):ℂ) * Complex.I
  let T := fun w => pencil J (A w) (B w) h
  let D := fun w => contraction J (A w) (B w) h
  let W := fun w => waveOp J (A w) (B w) h k
  let X := fun w => waveHS R b he J (A w) (B w) h k
  have hm : DifferentiableAt ℂ (fun w => c • gramCLM J (B w)) z :=
    (((gramCLM J).differentiableAt).comp z hb).const_smul c
  have ht : DifferentiableAt ℂ T z := ha.add hm
  have hi : DifferentiableAt ℂ (fun w => Ring.inverse (T w)) z :=
    (show DifferentiableAt ℂ Ring.inverse (T z) from
      (analyticAt_inverse (𝕜:=ℂ) hu.unit).differentiableAt).comp z ht
  have hd : DifferentiableAt ℂ D z := hi.mul hm
  have hw : DifferentiableAt ℂ W z :=
    (NormedSpace.exp_analytic (𝕂:=ℂ) (r • D z)).differentiableAt.comp z (hd.const_smul r)
  have hx : DifferentiableAt ℂ X z :=
    ((leftCLM b).differentiableAt.comp z (hw.mul hi)).clm_apply
      (((massCLM R he).differentiableAt.comp z hb).const_smul c)
  exact (tracePair.differentiableAt.comp z hx).clm_apply hx

end Polygon.Hexagon.Packet
