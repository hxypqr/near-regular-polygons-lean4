import Polygon.OrbitWordParamConeShift

/-! # Uniformly fixing the delay gate for a family of nearby pairs of rays -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Hexagon.Packet.Front 

structure RegularGate (u : Angle) (a b : ℝ) (g : Gate) where
  F : Params → ℝ → ℂ
  valid : ∀ z ∈ tube u g.d a b, ∀ t ∈ Icc 0 g.d,
        AnalyticAt ℝ (F z) t ∧ F z t = sample z t ∧
        ContDiffAt ℝ ∞ (Function.uncurry F) (z,t)

variable {u : Angle} {g : Gate}

lemma Legal.regular_gate (hu : Legal u) (ha : 0 < a) :
    ∃ g : Gate, Nonempty (RegularGate u a b g) := by
  obtain ⟨d,hd,F,hF⟩ := hu.tube (b:=b) ha
  obtain ⟨g,rfl⟩ := gate_exists hd
  exact ⟨g,⟨F,hF⟩⟩

namespace RegularGate
variable (G : RegularGate u a b g)
include G

theorem move_difference {W : Slab} (hw : W.Supported) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Metric.closedBall u g.d, ∀ r ∈ Icc a b, ∀ s ∈ Icc a b,
      ∀ (H : W.Captures (r+s)), W.hi < r+s+g.d → ∀ h p : ℝ,
      |p/h|^j * ‖H.gate.moving θ r s h p - g.moving θ r s h p‖ ≤ C := by
  let F := G.F
  have hF : ∀ z ∈ tube u g.d a b, ∀ t ∈ Icc 0 g.d,
      AnalyticAt ℝ (F z) t ∧ F z t = sample z t ∧
      ContDiffAt ℝ ∞ (Function.uncurry F) (z,t) := G.valid
  let D := fun z : Params => z.2.1.1+z.2.1.2
  let A := fun (z : Params) (t : ℝ) => deriv (F z) t * (W.χ (D z + t) - g.χ t)
  let P := fun z => W.Captures (D z) ∧ W.hi < D z+g.d
  have hA : ∀ z ∈ tube u g.d a b ×ˢ Icc 0 g.d, ContDiffAt ℝ ∞ (Function.uncurry A) z := by
    intro z hz
    have hc : ContDiff ℝ ∞ (fun z : Params × ℝ => W.χ (D z.1 + z.2) - g.χ z.2) := by
      have hc := W.smooth
      have hc' := g.smooth
      unfold D
      fun_prop
    exact (partial_smooth (hF z.1 hz.1 z.2 hz.2).2.2).mul hc.contDiffAt
  have hl (z : Params) (_ : z ∈ tube u g.d a b) (h : P z) :
      A z =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [h.1.gate.plateau,g.plateau] with t ht ht'
    change W.χ (D z+t) = 1 at ht
    simp [A,ht,ht']
  have hr (z : Params) (_ : z ∈ tube u g.d a b) (h : P z) :
      A z =ᶠ[𝓝 g.d] fun _ => 0 := by
    filter_upwards [(h.1.shifted hw h.2).vanishes,g.vanishes] with t ht ht'
    change W.χ (D z+t) = 0 at ht
    simp [A,ht,ht']
  obtain ⟨C,hC,hy⟩ := Flat.rapid g.pos P (compact_tube u g.d a b) hA hl hr j
  refine ⟨π*C,by positivity,fun θ hθ r hr s hs H hD h p => ?_⟩
  let Y := fun v => sample (θ,(r,s),v)
  have hm (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : (θ,(r,s),v) ∈ Cone.tube u g.d a b :=
    ⟨hθ,⟨hr,hs⟩,hv⟩
  have hc : ContinuousOn (Function.uncurry Y) (Set.Icc 0 1 ×ˢ Set.Icc 0 g.d) := by
    let ι := fun w : ℝ × ℝ => ((θ,(r,s),w.1),w.2)
    have hc : Continuous ι := by unfold ι; fun_prop
    have hc' : ContinuousOn (Function.uncurry F ∘ ι) (Set.Icc 0 1 ×ˢ Set.Icc 0 g.d) := by
      intro w hw
      exact (((hF _ (hm _ hw.1) _ hw.2).2.2.continuousAt).comp (f:=ι) hc.continuousAt).continuousWithinAt
    exact hc'.congr fun w hw => (hF _ (hm _ hw.1) _ hw.2).2.1.symm
  rw [Gate.moving,H.response_shifted hw hD]
  apply Slab.blend_difference (g:=g) (k:=H.shifted hw hD) rfl hc
  intro v hv
  let z : Params := (θ,(r,s),v)
  have hz := hm v hv
  have haF (t : ℝ) (ht : t ∈ Icc 0 g.d) := (hF z hz t ht).1
  have he (χ : ℝ → ℂ) : response (Y v) g.d χ (p/h) = response (F z) g.d χ (p/h) := by
    unfold response
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le g.pos.le] at ht
    dsimp only
    rw [(hF z hz t ht).2.1]
  rw [he,he,Slab.response_difference (k:=H.shifted hw hD) (g:=g) rfl haF]
  exact hy z hz ⟨H,hD⟩ _

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Metric.closedBall u g.d, Legal θ → ∀ r ∈ Set.Icc a b,
      ∀ s ∈ Set.Icc a b, ∀ h p, 0 < h → ε ≤ p →
      ‖g.moving θ r s h p - ↑(leading θ)‖ ≤ M*h := by
  have hd := g.pos
  let F := G.F
  have hF : ∀ z ∈ tube u g.d a b, ∀ t ∈ Icc 0 g.d,
      AnalyticAt ℝ (F z) t ∧ F z t = sample z t ∧
      ContDiffAt ℝ ∞ (Function.uncurry F) (z,t) := G.valid
  let X := fun z => deriv (F z) * g.χ
  have hX : ∀ z ∈ Cone.tube u g.d a b ×ˢ Set.Icc 0 g.d, ContDiffAt ℝ ∞ (Function.uncurry X) z := by
    intro z hz
    exact (partial_smooth (hF z.1 hz.1 z.2 hz.2).2.2).mul
      (g.smooth.contDiffAt.comp z (f:=Prod.snd) contDiff_snd.contDiffAt)
  obtain ⟨B,hB,hbound⟩ := uniform_tail hd (compact_tube u g.d a b) hX

  refine ⟨π*(B/ε),by positivity,fun θ hθ hl r hr s hs h p hh hp => ?_⟩
  let Y := fun v => sample (θ,(r,s),v)
  have hm (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : (θ,(r,s),v) ∈ Cone.tube u g.d a b :=
    ⟨hθ,⟨hr,hs⟩,hv⟩
  have hc : ContinuousOn (Function.uncurry Y) (Set.Icc 0 1 ×ˢ Set.Icc 0 g.d) := by
    let ι := fun w : ℝ × ℝ => ((θ,(r,s),w.1),w.2)
    have hc : Continuous ι := by unfold ι; fun_prop
    have hc' : ContinuousOn (Function.uncurry F ∘ ι) (Set.Icc 0 1 ×ˢ Set.Icc 0 g.d) := by
      intro w hw
      exact (((hF _ (hm _ hw.1) _ hw.2).2.2.continuousAt).comp (f:=ι) hc.continuousAt).continuousWithinAt
    exact hc'.congr fun w hw => (hF _ (hm _ hw.1) _ hw.2).2.1.symm
  have heq : (↑(leading θ):ℂ) = π • (↑(kernel θ 0):ℂ) := by
    rw [Complex.real_smul,← Complex.ofReal_mul,hl.value]
  rw [heq,mul_assoc]
  apply blend_bound g hc
  intro v hv
  let z : Params := (θ,(r,s),v)
  have hz := hm v hv
  have haF (t : ℝ) (ht : t ∈ Set.Icc 0 g.d) := (hF z hz t ht).1
  have he : response (Y v) g.d g.χ (p/h) = response (F z) g.d g.χ (p/h) := by
    unfold response
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hd.le] at ht
    dsimp only
    rw [(hF z hz t ht).2.1]
  have hz' : F z 0 = ↑(kernel θ 0) := by
    rw [(hF z hz 0 ⟨le_rfl,hd.le⟩).2.1]
    simp [z,sample,Front.offset]
  rw [he,step_response hd haF g.smooth g.plateau.eq_of_nhds g.vanishes.eq_of_nhds,
    hz',add_sub_cancel_left]
  have ht := hbound z hz (p/h)
  rw [abs_of_pos (div_pos (hε.trans_le hp) hh),div_mul_eq_mul_div,div_le_iff₀ hh] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hε,mul_comm]
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ht

end RegularGate


end Polygon.Transfer.NormalForm.Cone
