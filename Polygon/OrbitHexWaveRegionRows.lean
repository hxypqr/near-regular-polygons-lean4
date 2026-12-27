import Polygon.OrbitHexWavePatchPadded
import Polygon.CornerRateKernelTheorem

/-! An a.e. row identity on each mode extends to all complex L²
inputs, including arbitrary ambient inputs after projection. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Weierstrass
open Real Filter Topology MeasureTheory Tail CornerRate.Kernel
open scoped InnerProductSpace

variable {K : Body}

lemma extend_rows (T : Operators (Mass K)) (W : Plane → Ambient)
    (hw : ∀ i : ℕ, ∀ᵐ x ∂volume, (T (basis K i)).val x =
      ⟪W x,(basis K i).val⟫_ℂ) (v : Mass K) :
    ∀ᵐ x ∂volume, (T v).val x = ⟪W x,v.val⟫_ℂ := by
  let u := fun i => (basis K).repr v i • basis K i
  let w := fun i => (T (u i)).val
  have he : ∀ᵐ x ∂volume, ∀ i, w i x = ⟪W x,(u i).val⟫_ℂ := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [hw i,Lp.coeFn_smul ((basis K).repr v i) (T (basis K i)).val] with x hx hs
    unfold w u
    rw [map_smul]
    change (((basis K).repr v i • (T (basis K i)).val : Ambient) x) =
      ⟪W x,(basis K).repr v i • (basis K i).val⟫_ℂ
    rw [hs,Pi.smul_apply,hx,inner_smul_right,smul_eq_mul]
  have ht : Tendsto (fun n => ∑ i ∈ Finset.range n, w i) atTop (𝓝 (T v).val) :=
    ((((basis K).hasSum_repr v).mapL T).mapL (closed K).subtypeL).tendsto_sum_nat
  obtain ⟨φ,hφ,hh⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [he,hh,ae_all_iff.mpr (fun n =>
    Lp.coeFn_fun_finsetSum (Finset.range n) w)] with x hx hu hs
  have hz := ((((basis K).hasSum_repr v).mapL (closed K).subtypeL).mapL
    (innerSL ℂ (W x))).tendsto_sum_nat.comp hφ.tendsto_atTop
  exact tendsto_nhds_unique hu (hz.congr' (Eventually.of_forall fun n => by
    change (∑ i ∈ Finset.range (φ n), ⟪W x,(u i).val⟫_ℂ) =
      ((∑ i ∈ Finset.range (φ n), w i : Ambient) x)
    rw [hs]
    exact Finset.sum_congr rfl fun i _ => (hx i).symm))

def row (D : Rows K) (a : ℝ) (x : Plane) : Ambient :=
  complexify (Tail.Physical.embed K (D.row a x))

lemma row_ae (D : Rows K) {a : ℝ} (ha : 0 < a) (x : Plane) :
    ∀ᵐ y ∂volume, row D a x y = (killed K a x y : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Tail.Physical.embed K (D.row a x)),
    D.represents a ha x] with y hy hz
  exact hy.trans (congrArg Complex.ofRealCLM hz.symm)

lemma row_inner (D : Rows K) (a : ℝ) (x : Plane) (i : ℕ) :
    ⟪row D a x,(basis K i).val⟫_ℂ =
      ↑(⟪Tail.Physical.e K i,Tail.Physical.embed K (D.row a x)⟫_ℝ) := by
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Tail.Physical.embed K (D.row a x)),
    basis_mass K i] with y hy hz
  change row D a x y = (Tail.Physical.embed K (D.row a x) y : ℂ) at hy
  change (basis K i).val y = (Tail.Physical.e K i y : ℂ) at hz
  rw [hy,hz,RCLike.inner_apply,Real.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]

end Polygon.Hexagon.Packet.Spectral.Weierstrass
