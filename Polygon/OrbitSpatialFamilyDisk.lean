import Polygon.OrbitSpatialForcingMobile

/-! # A Banach disk for a bounded family of Schwartz packets

An absolutely summable combination of profiles has all weighted derivatives
bounded by the uniform seminorm times the coefficient norm. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set MeasureTheory Bornology
open scoped SchwartzMap ContDiff
variable {ι : Type}

namespace ProfileDisk

abbrev Coeff (ι : Type) := lp (fun _ : ι => ℂ) 1

theorem coeff_sum (c : Coeff ι) : HasSum (fun i => ‖c i‖) ‖c‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) c

variable {f : ι → 𝓢(Plane,ℂ)} (hf : IsVonNBounded ℂ (range f))

include hf in
lemma controls (l k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (i : ι) (x : Plane),
      ‖x‖^l * ‖iteratedFDeriv ℝ k (f i) x‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mp
    hf (l,k)
  exact ⟨M,hM,fun i x =>
    (SchwartzMap.le_seminorm ℂ l k _ x).trans (hm _ ⟨i,rfl⟩).le⟩

include hf in
lemma series (c : Coeff ι) :
    ContDiff ℝ ∞ (fun x => ∑' i, c i * f i x) ∧
    ∀ l k (M : ℝ), (∀ i x, ‖x‖^l * ‖iteratedFDeriv ℝ k (f i) x‖ ≤ M) →
      ∀ x, ‖x‖^l * ‖iteratedFDeriv ℝ k (fun y => ∑' i, c i * f i y) x‖ ≤ M*‖c‖ := by
  let u : ι → Plane → ℂ := fun i => (c i) • (⇑(f i))
  choose B _ hB using fun k => controls hf 0 k
  have hu (i) : ContDiff ℝ ∞ (u i) := ((f i).smooth ⊤).const_smul (c i)
  let v := fun k i => B k * ‖c i‖
  have hv (k : ℕ) (_ : (k : ℕ∞) ≤ ⊤) : Summable (v k) := (coeff_sum c).summable.mul_left _
  have hd (k : ℕ) (i : ι) (x : Plane) : ‖iteratedFDeriv ℝ k (u i) x‖ =
      ‖c i‖ * ‖iteratedFDeriv ℝ k (f i) x‖ := by
    unfold u
    rw [iteratedFDeriv_const_smul_apply ((f i).smooth k).contDiffAt,norm_smul]
  have hb (k : ℕ) (i : ι) (x : Plane) (_ : (k : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ k (u i) x‖ ≤ v k i := by
    rw [hd,mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hB k i x) (norm_nonneg _)
  refine ⟨contDiff_tsum hu hv hb,?_⟩
  intro l k M hm x
  change ‖x‖^l * ‖iteratedFDeriv ℝ k (fun y => ∑' i, u i y) x‖ ≤ _
  rw [iteratedFDeriv_tsum hu hv hb (le_top : (k : ℕ∞) ≤ ⊤)]
  have hs := (hv k le_top).of_nonneg_of_le (fun i => norm_nonneg _) (fun i => hb k i x le_top)
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (by positivity : 0 ≤ ‖x‖^l)).trans ?_
  rw [←tsum_mul_left,←(coeff_sum c).tsum_eq,←tsum_mul_left]
  refine (hs.mul_left _).tsum_le_tsum (fun i => ?_) ((coeff_sum c).summable.mul_left _)
  rw [hd,mul_comm ‖c i‖,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm i x) (norm_nonneg _)

def combine (c : Coeff ι) : 𝓢(Plane,ℂ) where
  toFun x := ∑' i, c i * f i x
  smooth' := (series hf c).1
  decay' l k := by
    obtain ⟨M,_,hm⟩ := controls hf l k
    exact ⟨_,(series hf c).2 l k M hm⟩

include hf in
lemma summable (c : Coeff ι) (x : Plane) : Summable fun i => c i * f i x := by
  obtain ⟨M,hM,hm⟩ := controls hf 0 0
  apply Summable.of_norm_bounded ((coeff_sum c).summable.mul_right M)
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using hm i x) (norm_nonneg _)

def combineL : Coeff ι →ₗ[ℂ] 𝓢(Plane,ℂ) where
  toFun := combine hf
  map_add' c d := by
    ext x
    change ∑' i, (c i + d i)*f i x = (∑' i, c i*f i x) + ∑' i, d i*f i x
    simp only [add_mul, (summable hf c x).tsum_add (summable hf d x)]
  map_smul' a c := by
    ext x
    change ∑' i, (a*c i)*f i x = a * ∑' i, c i*f i x
    simp only [mul_assoc,tsum_mul_left]

def combineCLM : Coeff ι →L[ℂ] 𝓢(Plane,ℂ) where
  toLinearMap := combineL hf
  cont := by
    apply WithSeminorms.continuous_normedSpace_dom _ (schwartz_withSeminorms ℂ Plane ℂ)
    rintro ⟨l,k⟩
    obtain ⟨M,hM,hm⟩ := controls hf l k
    refine ⟨⟨M,hM.le⟩,fun c => ?_⟩
    exact SchwartzMap.seminorm_le_bound ℂ l k (combine hf c)
      (mul_nonneg hM.le (norm_nonneg c)) ((series hf c).2 l k M hm)

include hf in
set_option maxHeartbeats 700000 in
lemma lifts (i : ι) : ∃ c : Coeff ι, ‖c‖ = 1 ∧ combineCLM hf c = f i := by
  classical
  refine ⟨lp.single 1 i 1,(lp.norm_single (E:=fun _ : ι => ℂ) (by norm_num : (0:ENNReal) < 1) i (1:ℂ)).trans norm_one,?_⟩
  ext x
  change ∑' j, (lp.single 1 i 1 : Coeff ι) j * f j x = f i x
  rw [tsum_eq_single i,lp.single_apply_self,one_mul]
  intro j hj
  rw [lp.single_apply_ne _ _ _ hj,zero_mul]

end ProfileDisk
end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
