import Polygon.OrbitHexWaveSommerfeldDirectionsSlot

/-! At the coherent packet scale the k-th derivative of a directional
cutoff costs (sqrt h / a)^k. This is small at the truncation scale. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate

private def zoom {r : ℝ} (hr : 0 < r) : Plane ≃L[ℝ] Plane where
  toFun p := r • p
  invFun p := r⁻¹ • p
  map_add' p q := smul_add _ p q
  map_smul' t p := smul_comm _ t p
  left_inv p := inv_smul_smul₀ hr.ne' p
  right_inv p := smul_inv_smul₀ hr.ne' p
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem norm_rescale {r : ℝ} (hr : 0 < r) (f : Plane → ℂ) (c y : Plane) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun p => f (c+r • p)) y‖ =
      r^k * ‖iteratedFDeriv ℝ k f (c+r • y)‖ := by
  let g := fun p => f (c+p)
  let L := zoom hr
  have he := L.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ
    (x:=y) (mem_univ _) k
  simp only [preimage_univ,iteratedFDerivWithin_univ] at he
  have hv : iteratedFDeriv ℝ k (fun p => f (c+r • p)) y =
      r^k • iteratedFDeriv ℝ k g (L y) := by
    change iteratedFDeriv ℝ k (g ∘ L) y = _
    rw [he]
    ext1 v
    change iteratedFDeriv ℝ k g (L y) (fun i => r • v i) =
      r^k • iteratedFDeriv ℝ k g (L y) v
    simpa using (iteratedFDeriv ℝ k g (L y)).map_smul_univ (fun _ => r) v
  rw [hv,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r^k)]
  unfold g
  rw [iteratedFDeriv_comp_add_left]
  rfl

theorem packet_power {h : ℝ} (hh : 0 < h) (m k : ℕ) :
    (√h)^k * ((h ^ angleExponent m)⁻¹)^k = h^((k:ℝ)/(4*((m:ℝ)+1))) := by
  rw [←mul_pow,←div_eq_mul_inv,sqrt_eq_rpow,←Real.rpow_sub hh,
    ←Real.rpow_mul_natCast hh.le]
  congr 1
  unfold angleExponent
  ring

end Polygon.Transfer.NormalForm.Sectors.Annulus

namespace Polygon.Transfer.Shear.Billiard.Angular
open Real Set OrbitMark OrbitFactor CornerRate NormalForm NormalForm.Sectors Hexagon.Packet.Spectral
open Hexagon.Packet.Strict MeasureTheory Annulus
variable {n : ℕ} [NeZero n]

theorem Screen.packet_jets {r : ℝ} (hr : 0 < r) (R : ℝ) (D : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : space n) (i : Fin n) (B : ℝ) (m : ℕ) (h : ℝ) (u : FilterMask),
      Screen z i B (h ^ angleExponent m) D u → h ∈ Ioc (0:ℝ) 1 →
      ∀ (c y : Plane) (δ : ℝ), δ ∈ Ioo (0:ℝ) π →
      let x := c+√h • y
      centerFrame z i x ∈ Sector.cone δ → r ≤ dist x (point (i+1) z) →
      dist x (point (i+1) z) ≤ R →
        ‖iteratedFDeriv ℝ k (fun p => u.f (c+√h • p)) y‖ ≤
          C*h^((k:ℝ)/(4*((m:ℝ)+1))) ∧
        ‖iteratedFDeriv ℝ k (fun p => 1-u.f (c+√h • p)) y‖ ≤
          C*h^((k:ℝ)/(4*((m:ℝ)+1))) := by
  obtain ⟨C,hC,hc⟩ := Screen.jets (n:=n) hr R D k
  refine ⟨C,hC,fun z i B m h u hu hh c y δ hd => ?_⟩
  dsimp only
  intro hx h₀ h₁
  have hα : 0 ≤ angleExponent m := by
    unfold angleExponent
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have ha : h ^ angleExponent m ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hh.1 _,Real.rpow_le_one hh.1.le hh.2 hα⟩
  obtain ⟨hp,hq⟩ := hc z i B _ u hu ha _ δ hd hx h₀ h₁
  have hs := sqrt_pos.mpr hh.1
  rw [norm_rescale hs u.f c y k,
    norm_rescale hs (fun q => 1-u.f q) c y k,←packet_power hh.1 m k,
    mul_left_comm C]
  exact ⟨mul_le_mul_of_nonneg_left hp (by positivity),
    mul_le_mul_of_nonneg_left hq (by positivity)⟩

end Polygon.Transfer.Shear.Billiard.Angular

