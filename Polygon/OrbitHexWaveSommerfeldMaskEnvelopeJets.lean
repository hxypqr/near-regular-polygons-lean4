import Polygon.OrbitHexWaveSommerfeldMaskScale
import Polygon.OrbitHexWaveSommerfeldMaskEnvelope

/-! Uniform fixed-unit-scale amplitude estimates for rejected packets at shielded passages. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff

set_option maxHeartbeats 550000 in
theorem Shielded.envelope_jets (H : Y.Shielded Z S w i) (D : ℕ → ℝ) (k : ℕ)
    (F : Coherent.Profile) (hf : ContDiff ℝ ∞ F.g)
    (hg : Function.support F.g ⊆ Metric.ball 0 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
    ∀ (B : ℝ) (m : ℕ) (h : ℝ) (u : FilterMask),
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) D u →
    h ∈ Ioc (0:ℝ) 1 →
    (Y.A.supports (w (previous i))).Nonempty → (Y.A.supports (w i)).Nonempty →
    ∀ j ∈ ({w (previous i),w i} : Set (Fin Y.A.count)), ∀ c y : Plane,
    c + √h • y ∈ interior K.pts →
      ‖iteratedFDeriv ℝ k (F.envelope c h (Y.A.m j) u) y‖ ≤ M := by
  have hs : HasCompactSupport F.g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hg.trans Metric.ball_subset_closedBall)
  choose A ha using fun l : ℕ =>
    (hs.iteratedFDeriv l).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (m:=l) (WithTop.coe_le_coe.mpr (le_top : (l:ℕ∞) ≤ ⊤)))
  have hA (l : ℕ) : 0 ≤ A l := (norm_nonneg _).trans (ha l 0)
  choose C hC hc using H.packet_gates D
  refine ⟨∑ l ∈ Finset.range (k+1), (k.choose l:ℝ) * A l * C (k-l),
    Finset.sum_nonneg (fun l _ => mul_nonneg (mul_nonneg (by positivity) (hA l)) (hC _)),?_⟩
  filter_upwards [eventually_all.mpr (fun l : Fin (k+1) => hc l.val)] with z hz
  intro K G B m h u hu hh h₁ h₂ j hj c y hy
  let U : Set Plane := {p | c+√h • p ∈ interior K.pts}
  let w₀ := fun p : Plane => outsideWeight (Y.A.m j) u (c+√h • p)
  have ho : IsOpen U := isOpen_interior.preimage
    (by fun_prop : Continuous (fun p : Plane => c+√h • p))
  have hw : ContDiffOn ℝ ∞ w₀ U :=
    (Y.fine.smooth.outsideWeight_smooth hu G j).comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : Plane => c+√h • p)).contDiffOn (fun _ hp => hp)
  have he (φ : Plane → ℂ) (l : ℕ) :
      iteratedFDerivWithin ℝ l φ U y = iteratedFDeriv ℝ l φ y :=
    iteratedFDerivWithin_of_isOpen l ho hy
  have ht := norm_iteratedFDerivWithin_mul_le hf.contDiffOn hw ho.uniqueDiffOn
    (x:=y) hy (n:=k) (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤))
  simp only [he] at ht
  refine ht.trans (Finset.sum_le_sum ?_)
  intro l _
  have hb := (hz ⟨k-l,by omega⟩ G B m h u hu hh h₁ h₂ j hj c y hy).2
  have hl : h^(((k-l:ℕ):ℝ)/(4*((m:ℝ)+1))) ≤ 1 :=
    Real.rpow_le_one hh.1.le hh.2 (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha l y) (by positivity))
    (hb.trans (mul_le_of_le_one_right (hC _) hl)) (norm_nonneg _)
    (mul_nonneg (by positivity) (hA l))

end Polygon.Transfer.NormalForm.Sectors.Mesh

