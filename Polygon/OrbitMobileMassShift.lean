import Polygon.OrbitMobileMassHex

/-! # Uniform variation under simultaneous motion of masks and sample sites -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical ContDiff
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (F E)} {x z : space 6} {k : ℕ}

namespace HexSamples
variable (A : HexSamples P r F) (B : Mobile Y Z)

theorem mobile_perturbation (hE : Isolated E) (w : Y.SlotWord (F E)) (i : Fin 48) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 (baseLength (trials j)), ∀ z u X,
      max ‖z‖ (dist X (A.sites hE i u) + dist u t) ≤ 1 →
        |B.gateProduct r z X w - A.mobileWeights B 0 E w i t| ≤
          K * max ‖z‖ (dist X (A.sites hE i u) + dist u t) := by
  let V := A.sites hE i
  have hv : Continuous V :=
    (show LipschitzWith 1 V from LipschitzWith.of_dist_le_mul fun s t => by
      simpa using A.sites_nonexpanding hE i s t).continuous
  let W := fun t => ((0:space 6),V t)
  let L := baseLength (trials j)
  obtain ⟨a,ha⟩ := ((isCompact_Icc (a:=0) (b:=L)).image
    (show Continuous W from continuous_const.prodMk hv)).isBounded.subset_closedBall 0
  let D := Metric.closedBall (0 : space 6 × (Fin ((F E).degree+1) → Plane)) (a+1)
  have hd := B.gateProduct_smooth r w
  have hD : IsCompact D := isCompact_closedBall _ _
  let g := fun a : space 6 × (Fin ((F E).degree+1) → Plane) => B.gateProduct r a.1 a.2 w
  obtain ⟨b,hb⟩ := hD.exists_bound_of_continuousOn (f:=fderiv ℝ g)
    (hd.continuous_fderiv (by simp)).continuousOn
  refine ⟨|b|,abs_nonneg _,?_⟩
  intro t ht z u X hu
  have h₁ : dist (z,X) (W t) ≤ max ‖z‖ (dist X (V u) + dist u t) := by
    rw [Prod.dist_eq]
    exact max_le_max (dist_zero_right z).le ((dist_triangle X (V u) (V t)).trans
      (add_le_add le_rfl (A.sites_nonexpanding hE i u t)))
  have h₂ : dist (W t) 0 ≤ a := Metric.mem_closedBall.mp (ha ⟨t,ht,rfl⟩)
  have h₃ : (z,X) ∈ D := Metric.mem_closedBall.mpr
    ((dist_triangle (z,X) (W t) 0).trans ((add_le_add (h₁.trans hu) h₂).trans_eq (add_comm _ _)))
  have h₄ : W t ∈ D := Metric.mem_closedBall.mpr (by linarith)
  have hm := (convex_closedBall (0 : space 6 × (Fin ((F E).degree+1) → Plane))
    (a+1)).norm_image_sub_le_of_norm_fderiv_le (fun p _ =>
      hd.differentiable (by simp) p) hb h₄ h₃
  rw [Real.norm_eq_abs,←dist_eq_norm] at hm
  rw [A.mobileWeights_eq B 0 hE w i t]
  exact hm.trans (mul_le_mul (le_abs_self _) h₁ dist_nonneg (abs_nonneg _))

theorem mobileMass_bound (hE : Isolated E) (w : Y.SlotWord (F E)) (i : Fin 48) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : space 6, ‖z‖ ≤ 1 →
    |A.mobileMass B z E w i - A.mobileMass B 0 E w i| ≤ K * ‖z‖ := by
  let L := baseLength (trials j)
  have hL : 0 < L := (A.physical i).chain.pos
  have hv : Continuous (A.sites hE i) :=
    (show LipschitzWith 1 (A.sites hE i) from LipschitzWith.of_dist_le_mul fun s t => by
      simpa using A.sites_nonexpanding hE i s t).continuous
  have hu (z : space 6) : IntegrableOn (A.mobileWeights B z E w i) (Icc 0 L) := by
    have he : A.mobileWeights B z E w i = fun t => B.gateProduct r z (A.sites hE i t) w :=
      funext (A.mobileWeights_eq B z hE w i)
    rw [he]
    exact ((B.gateProduct_smooth r w).continuous.comp
      (continuous_const.prodMk hv)).continuousOn.integrableOn_Icc
  obtain ⟨K,hK,hk⟩ := A.mobile_perturbation B hE w i
  refine ⟨L*K,by positivity,?_⟩
  intro z hz
  rw [mobileMass,mobileMass,←integral_sub (hu z) (hu 0),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (s:=Icc 0 L) (C:=K*‖z‖) measure_Icc_lt_top.ne) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht' := hk t ht z t (A.sites hE i t)
    rw [dist_self,dist_self,add_zero,max_eq_left (norm_nonneg _)] at ht'
    rw [Real.norm_eq_abs,A.mobileWeights_eq B z hE w i t]
    exact ht' hz
  rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero,smul_eq_mul,mul_assoc]

def travellingMass (B : Mobile Y Z) (r : ℝ) (w : Y.SlotWord (F E))
    (V : ℝ → ℝ → ℝ → Fin ((F E).degree+1) → Plane) (x : space 6) (h s : ℝ) :=
  ∫ t in Icc 0 (baseLength (trials j)), B.gateProduct r (h • s • x) (V h s t) w

variable {A} {hE : Isolated E} {i : Fin 48}
    {V : ℝ → ℝ → ℝ → Fin ((F E).degree+1) → Plane}

theorem Moving.travelling (hV : A.Moving hE i V) (w : Y.SlotWord (F E)) (x : space 6) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      |travellingMass (F:=F) (E:=E) B r w V x h s - A.mobileMass B 0 E w i| ≤
        K * h^((1:ℝ)/4) := by
  let L := baseLength (trials j)
  have hL : 0 < L := (A.physical i).chain.pos
  obtain ⟨K,hK,hk⟩ := A.mobile_perturbation B hE w i
  obtain ⟨M,hM,hm⟩ := hV
  have ht : Tendsto (fun h : ℝ => h * ‖x‖) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have he := hi.mul_const ‖x‖
    rw [zero_mul] at he
    exact he
  let N := max ‖x‖ M
  have hN : 0 ≤ N := hM.trans (le_max_right _ _)
  refine ⟨L * (K*N),by positivity,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one),
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hh (hp : 0 < h) hu h1 s hs
  have h₁ : ‖h • s • x‖ ≤ h * ‖x‖ := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hs.2) hp.le
  have h₂ : ‖h • s • x‖ ≤ N * h^((1:ℝ)/4) := by
    have hg : h ≤ h^((1:ℝ)/4) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp h1.le
        (show (1:ℝ)/4 ≤ 1 by norm_num)
    exact h₁.trans ((mul_comm _ _).le.trans (mul_le_mul (le_max_left _ _) hg hp.le hN))
  obtain ⟨hc,he⟩ := hh s hs
  have hv : Continuous (A.sites hE i) :=
    (show LipschitzWith 1 (A.sites hE i) from LipschitzWith.of_dist_le_mul fun s t => by
      simpa using A.sites_nonexpanding hE i s t).continuous
  have h₃ : IntegrableOn (fun t => B.gateProduct r (h • s • x) (V h s t) w) (Icc 0 L) :=
    ((B.gateProduct_smooth r w).continuous.comp_continuousOn
      (continuousOn_const.prodMk hc)).integrableOn_Icc
  have h₄ : IntegrableOn (A.mobileWeights B 0 E w i) (Icc 0 L) := by
    rw [show A.mobileWeights B 0 E w i = fun t => B.gateProduct r 0 (A.sites hE i t) w from
      funext (A.mobileWeights_eq B 0 hE w i)]
    exact ((B.gateProduct_smooth r w).continuous.comp
      (continuous_const.prodMk hv)).continuousOn.integrableOn_Icc
  rw [travellingMass,mobileMass,←integral_sub h₃ h₄,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (s:=Icc 0 L) (C:=K*(N*h^((1:ℝ)/4))) measure_Icc_lt_top.ne) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc,he] with t ht' hu'
    obtain ⟨u,ha⟩ := hu'
    obtain ⟨hb,hc'⟩ := le_min_iff.mp ha
    rw [Real.norm_eq_abs]
    exact (hk t ht' _ u _ (max_le (h₁.trans hu.le) hb)).trans
      (mul_le_mul_of_nonneg_left (max_le h₂
        (hc'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))) hK)
  rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero,smul_eq_mul]
  ring

theorem Moving.travelling_rate (hV : A.Moving hE i V) (w : Y.SlotWord (F E))
    (C : Cutoff) (x : space 6) :
    Rate (target 3) (fun h s =>
      travellingMass (F:=F) (E:=E) B r w V x h s • hexDensity j C x i h s -
        A.mobileMass B 0 E w i • hexDensity j C x i h s) := by
  obtain ⟨K,hK,hk⟩ := hV.travelling B w x
  obtain ⟨D,hD,hd⟩ := hexDensity_bound j C i
  refine ⟨K*D,?_⟩
  filter_upwards [hk,self_mem_nhdsWithin] with h hh (hp : 0 < h) s hs
  rw [←sub_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul (hh s hs) (hd x h hp s) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show target 3 = (1:ℝ)/4 + 1/2 by norm_num [target],Real.rpow_add hp]
  ring

end HexSamples
end Polygon.Transfer.NormalForm.Sectors
