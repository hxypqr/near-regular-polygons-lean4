import Polygon.OrbitHexWaveSommerfeldMaskRows
import Polygon.OrbitHexWaveSommerfeldMaskChi

/-! The compact physical output support and the label-dependent
frequency integral contribute one constant for the entire mesh. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter ContinuousLinearMap Real
open Transfer NormalForm.Cone NormalForm.Sectors NormalForm.Sectors.CutOrder
open scoped InnerProductSpace ComplexConjugate
variable {K : Body} {N : ℕ} {A : Layout N} {W : Slab} {C : Cutoff}
    {h t δ : ℝ} {T : Plane → Plane} {i j : Fin A.count} {L : Operators Ambient}
    {m u : FilterMask}

lemma scalar_norm {U V : Set Plane} {M : ℝ} {v : Ambient} {f : Plane → ℂ}
    (hV : IsCompact V) (hU : U ⊆ V) (hm : 0 ≤ M)
    (he : ∀ᵐ x ∂volume, v x = U.indicator f x) (hb : ∀ x ∈ U, ‖f x‖ ≤ M) :
    ‖v‖ ≤ √(volume.real V) * M := by
  have hi : Integrable (fun x => ‖v x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp v)
  have hv := hV.measurableSet
  have hj : Integrable (V.indicator fun _ => M^2) :=
    (integrable_indicator_iff hv).mpr (integrableOn_const hV.measure_lt_top.ne)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [←Hexagon.Packet.Strict.square_integral,mul_pow,sq_sqrt measureReal_nonneg]
  refine (integral_mono_ae hi hj ?_).trans (le_of_eq ?_)
  · filter_upwards [he] with x hx
    rw [hx]
    by_cases h : x ∈ U
    · rw [indicator_of_mem h,indicator_of_mem (hU h)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb x h) 2
    rw [indicator_of_notMem h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact indicator_nonneg (fun _ _ => sq_nonneg M) _
  rw [integral_indicator hv,setIntegral_const,smul_eq_mul]

theorem pinned_constant (A : Layout N) (C D : Cutoff) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin A.count, ∀ l : TimeSlot,
      √(volume.real (A.supports i)) * chiCost (l.bandpass C D) ≤ B := by
  classical
  let U : Finset TimeSlot := {.ordinary .empty,.ordinary .wide,.ordinary .final,.test false,.test true}
  have hu (i : TimeSlot) : i ∈ U := by
    cases i with
    | ordinary p => cases p <;> simp [U]
    | test b => cases b <;> simp [U]
  let F (l : TimeSlot) := chiCost (l.bandpass C D)
  have hf (l : TimeSlot) : 0 ≤ F l := chiCost_nonneg _
  let G (i : Fin A.count) := √(volume.real (A.supports i))
  have hg (i) : 0 ≤ G i := sqrt_nonneg _
  have hi : 0 ≤ ∑ i, G i := Finset.sum_nonneg (fun i _ => hg i)
  have hj : 0 ≤ ∑ l ∈ U, F l := Finset.sum_nonneg (fun l _ => hf l)
  exact ⟨_,mul_nonneg hi hj,fun i l => mul_le_mul
    (Finset.single_le_sum (f:=G) (fun i _ => hg i) (Finset.mem_univ i))
    (Finset.single_le_sum (f:=F) (fun l _ => hf l) (hu l)) (hf l) hi⟩

end Polygon.Hexagon.Packet.Spectral.Window

