import Polygon.OrbitPacketBridgeRate
import Polygon.OrbitWordParamConeJetPacketTransport

/-! # Physical operator estimates at a marked folded packet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff
open Coherent Coherent.Moving CutOrder Wall Shear.Billiard Shear.Billiard.Angular
open ContinuousLinearMap Evolution Transfer.Ray
open scoped SchwartzMap ComplexConjugate
variable {b a : ℝ} {U : Set 𝓢(Plane,ℂ)}

private def nullScreen : FilterMask :=
  ⟨fun _ => 0,aestronglyMeasurable_const,ae_of_all _ fun _ => by simp⟩

private lemma reject_null (v : FilterMask) : reject v nullScreen = v.multiplier := by
  ext1 f
  apply Lp.ext
  filter_upwards [reject_ae v nullScreen f,v.clip_ae f] with x h h'
  exact h.trans (Eq.trans (by simp [outsideWeight,nullScreen]) h'.symm)

set_option maxHeartbeats 1300000 in
theorem terminal_action (F : Mobile Y Z) (hc : Away C) (hd : Away D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : space N) (hF : F.Ready z),
    let K := body hn hR z
    let Y' := F.place z hF
    Tail.Fan.NormalData K z → ∀ h : ℝ, 0 < h → ∀ (v : Ambient) (M : ℝ), 0 ≤ M →
    (∀ κ : ℝ, ((S.label i).bandpass C D).chi 3 κ ≠ 0 →
      Y.GatePair F.G Z S w i z K h κ (elapsed P S i) v M) →
    let P₀ := Y'.passes Z hc hd K h S
    let W := Y'.gates S w
    ‖(Y'.barriers S w (previous i) * CutOrder.front W P₀ i) v‖ ≤ B/h*M ∧
    ‖adjoint ((W (previous i)).multiplier * CutOrder.front W P₀ i)
       (mirrorWave v)‖ ≤ B/h*M := by
  obtain ⟨B,hB,hp⟩ := pinned_bounds_of_supports Y Z hc hd
  refine ⟨B,hB,?_⟩
  intro z hF K Y' hK h hh v M hM hgate P₀ W
  have h₀ : ∀ x, ∃ a : ℝ, nullScreen.f x = ↑a := fun _ => ⟨0,Complex.ofReal_zero.symm⟩
  have hp' := hp Y' hF.double (fun j => ⟨j,hF.support j⟩) hF.valid hK hh S w i h₀
  constructor
  · have h₁ := (hp' v hM).1
    simp only [reject_null,mul_assoc] at h₁
    apply h₁
    intro x hx κ hk
    exact (hgate κ hk).2 x ⟨hF.support _ hx.1,hx.2⟩
  have h₂ := (hp' (mirrorWave v) hM).2
  simp only [reject_null] at h₂
  apply h₂
  intro y hy κ hk
  have hb := (hgate κ hk).1 y ⟨hF.support _ hy.1,hy.2⟩
  apply le_trans (le_of_eq ?_) hb
  rw [← Complex.norm_conj,←integral_conj]
  apply congrArg norm
  have he : (Y'.gates S w (previous i)).multiplier (mirrorWave v) =
      mirrorWave ((F.G.m z (w (previous i))).multiplier v) :=
    mirror_gate F.G z _ v
  rw [he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (μ:=volume)
    (mirror_ae ((F.G.m z (w (previous i))).multiplier v))] with x hx
  rw [map_mul,hx,starRingEnd_self_apply,starRingEnd_self_apply]
  rfl

private lemma mirror_scalar (β : ℂ) (v : Ambient) :
    mirrorWave (β • v) = conj β • mirrorWave v := by
  apply Lp.ext
  filter_upwards [mirror_ae (β • v),mirror_ae v,Lp.coeFn_smul β v,
    Lp.coeFn_smul (conj β) (mirrorWave v)] with x hx hy hu hv
  rw [hx,hu,hv,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hy,map_mul]

lemma action_approx {h q T B M : ℝ}
    {v u : Ambient} {β : ℂ} (hβ : ‖β‖ = 1) (hu : ‖u - β • v‖ ≤ M*h^q)
    {A : Operators Ambient} (hA : ‖A‖ ≤ B) (hv : ‖A v‖ ≤ T*h^q) :
    ‖A u‖ ≤ (B*M + T)*h^q := by
  have hb := (norm_nonneg _).trans hA
  have he := (A.le_opNorm (u - β • v)).trans (mul_le_mul hA hu (norm_nonneg _) hb)
  rw [map_sub,map_smul] at he
  have he' : ‖β • A v‖ ≤ T*h^q := by rwa [norm_smul,hβ,one_mul]
  rw [add_mul,mul_assoc]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he he')

lemma action_approx_mirror {h q T B M : ℝ}
    {v u : Ambient} {β : ℂ} (hβ : ‖β‖ = 1) (hu : ‖u - β • v‖ ≤ M*h^q)
    {A : Operators Ambient} (hA : ‖A‖ ≤ B) (hv : ‖A (mirrorWave v)‖ ≤ T*h^q) :
    ‖A (mirrorWave u)‖ ≤ (B*M + T)*h^q := by
  refine action_approx (β:=conj β) (by simpa using hβ) ?_ hA hv
  rw [←mirror_scalar,←mirror_sub,mirror_norm]
  exact hu

end Polygon.Transfer.NormalForm.Sectors.Mesh
