import Polygon.OrbitWordParamConeSiteMeas

/-! # Integrated comparison to the stationary model for any admissible spatial taper -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors
namespace Slab
variable {n m : ℕ} [NeZero n] (D : Circuit n (m+1)) (W : Fin (m+1) → Local)
variable {K : Body} {z : space n}

theorem physical_bound {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {z : space n} {X}, Valid D W z X → ∀ f T : Arms m, (∀ i, ε ≤ f i) →
      ‖atSites D W z X f T h‖ ≤ M := by
  choose M B hm _ he using fun i => (W i).estimates hε 0
  have hm' : 0 ≤ ∏ i, M i := Finset.prod_nonneg fun i _ => hm i
  refine ⟨‖((↑(2*π*h):ℂ)⁻¹)^(m+1)‖ * (∏ i, M i),by positivity,?_⟩
  intro z X hx f T hf
  rw [atSites,scaled,physical,norm_mul,norm_mul,norm_pow (-1:ℂ),norm_neg,norm_one,
    one_pow,one_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => (he i _ _ _ (hx i) h (f i) (T i) hh hu (hf i)).1)

def actualIntegral (z : space n) {T s : Arms m} {p : ℝ} (Y : Chart (lengths D z) T s p)
    (b : V m → ℂ) (h : ℝ) :=
  ∫ x in Y.g '' Y.U, b x * atSites D W z (sites D z s x) (frequency p x) T h

theorem integral_bound {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Body} {z : space n}, Tail.Fan.NormalData K z →
      ∀ {T s : Arms m} {p : ℝ} (Y : Chart (lengths D z) T s p) (b : V m → ℂ),
        IntegrableOn b (Y.g '' Y.U) →
        (∀ x, b x ≠ 0 → Valid D W z (sites D z s x) ∧ ∀ i, ε ≤ frequency p x i) →
        ∀ h : ℝ, 0 < h → h ≤ 1 →
          ‖actualIntegral D W z Y b h - siteIntegral D z (fun i => (W i).g) Y b h‖ ≤
          (∫ x in Y.g '' Y.U, ‖b x‖) * (C*h^j) := by
  obtain ⟨C,hC,hc⟩ := compare_sites D W hε j
  refine ⟨C,hC,?_⟩
  intro K z H T s p Y b hb hu h hh hh'
  let μ := volume.restrict (Y.g '' Y.U)
  let F := fun x => atSites D W z (sites D z s x) (frequency p x) T h
  let G := fun x => mix D (sitePulse D z (fun i => (W i).g) T h (frequency p x) (sites D z s x))
  have hi : Integrable b μ := hb
  have hF : Measurable F := sites_physical_meas D W H s T p h
  have hG : Measurable G := sites_model_meas D z s T p h _
  have he (x : V m) : ‖b x * F x - b x * G x‖ ≤ ‖b x‖ * (C*h^j) := by
    by_cases hz : b x = 0
    · simp [hz]
    obtain ⟨hv,hf⟩ := hu x hz
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (hc H _ hv _ T h hh hh' hf) (norm_nonneg _)
  obtain ⟨M,hM,hm⟩ := physical_bound D W hε hh hh'
  have hf : Integrable (fun x => b x * F x) μ := by
    refine (hi.norm.mul_const M).mono' (hi.aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    by_cases hz : b x = 0
    · simp [hz]
    obtain ⟨hv,hf⟩ := hu x hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hm hv _ T hf) (norm_nonneg _)
  have hg : Integrable (fun x => b x * G x) μ := by
    refine (hi.norm.mul_const (M+C*h^j)).mono'
      (hi.aestronglyMeasurable.mul hG.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    by_cases hz : b x = 0
    · simp [hz]
    obtain ⟨hv,hf⟩ := hu x hz
    rw [mul_add]
    refine (norm_le_norm_sub_add _ (b x*F x)).trans ?_
    rw [norm_sub_rev,add_comm]
    refine add_le_add ?_ (he x)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hm hv _ T hf) (norm_nonneg _)
  change ‖(∫ x, b x * F x ∂μ) - ∫ x, b x * G x ∂μ‖ ≤ (∫ x, ‖b x‖ ∂μ) * (C*h^j)
  rw [←integral_sub hf hg,←integral_mul_const]
  exact norm_integral_le_of_norm_le (hi.norm.mul_const _) (Eventually.of_forall he)

end Slab


end Polygon.Transfer.NormalForm.Cone
