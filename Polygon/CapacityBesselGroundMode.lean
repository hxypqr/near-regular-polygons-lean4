import Polygon.CapacityBesselTransfer
import Polygon.CapacityBesselPlanarInputs
import Polygon.CapacityLiftTest

/-! The inner correction vanishes on the missed sector. Its energy
therefore bounds the actual integral of the outer ground-state energy
there. No angular or radial integrability is assumed. -/

noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory OrbitMark Metric Real
open scoped NNReal

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body}

theorem Family.off_inner (F : Family A R P K) (i : ℕ) :
    ∀ᵐ p ∂volume, p ∉ (aligned (K i) R).pts →
      ((F.spaces.pair i).outerMode 0).val p = ((F.spaces.pair i).missing 0).val p := by
  let u := (F.spaces.pair i).outerMode 0
  let v := (F.spaces.pair i).missing 0
  have hh : realize A (u-v) ∈ Strict.H0 (aligned (K i) R) := F.mode_difference i
  filter_upwards [Strict.vanish_grad hh, Lp.coeFn_sub u.val v.val] with p hp he ha
  have hz : (u.val - v.val : Strict.Vector) p = 0 := hp fun h => ha (interior_subset h)
  exact sub_eq_zero.mp (he.symm.trans hz)

lemma missed_aligned {v : Plane} {b : ℝ} {Q R : Body} (hd : Disjoint (ball v b) Q.pts) :
    Disjoint (ball (optimal Q R v) b) (aligned Q R).pts := by
  rw [disjoint_left]
  rintro _ hp ⟨q,hq,rfl⟩
  rw [mem_ball,IsometryEquiv.dist_eq] at hp
  exact disjoint_left.mp hd (mem_ball.mpr hp) hq

def SectorArc (F : Family A R P K) (ν₀ : ℝ) : Prop :=
  ∃ (δ ρ : ℝ) (L : ℝ≥0), 0 < δ ∧ 0 < ρ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ v ∈ (P i).pts.extremePoints ℝ,
      ∃ (S : Bessel.Chart) (f : Plane → ℝ), S.vertex = optimal (K i) R v ∧ S.ρ = ρ ∧
        S.ν ≤ ν₀ + η ∧ S.Classical f (eigen (P i) 0) ∧ eigen (P i) 0 * S.ρ^2 ≤ 1 ∧
        S.Ground f δ L ∧
        ∀ᵐ p ∂volume, p ∈ S.cut S.ρ →
          ‖fderiv ℝ f p‖ = ‖((F.spaces.pair i).outerMode 0).val p‖

theorem SectorArc.bessel {F : Family A R P K} {ν₀ : ℝ} (H : SectorArc F ν₀) :
    BesselArc P K (fun i => (F.spaces.pair i).energy 0) ν₀ := by
  obtain ⟨δ,ρ,L,hδ,hρ,hh⟩ := H
  refine ⟨δ,ρ,L,hδ,hρ,?_⟩
  intro η he
  filter_upwards [hh η he] with i hi v hv
  obtain ⟨S,f,hv',hr,hν,h,h₁,hp,hm⟩ := hi v hv
  have h₀ := (eigen_pos (P i) 0).le
  let T := h.sector h₀ h₁
  refine ⟨T,hν,h.positive h₀ h₁ hp,?_⟩
  rw [← hr]
  intro b hb hb' hd
  have hd' : Disjoint (ball S.vertex b) (aligned (K i) R).pts := by
    rw [hv']
    exact missed_aligned hd
  have hh' : ∀ᵐ p ∂volume, p ∈ S.cut S.ρ → p ∉ (aligned (K i) R).pts →
      ‖fderiv ℝ f p‖ = ‖((F.spaces.pair i).missing 0).val p‖ := by
    filter_upwards [hm,F.off_inner i] with p h₁ h₂ h₃ h₄
    exact (h₁ h₃).trans (congrArg norm (h₂ h₄))
  have hc := h.transfer h₀ h₁ hh' hb hb' hd'
  obtain ⟨ha,hb''⟩ := h.integrable h₀ h₁ hb hb'
  have eq (s : ℝ) (hs : s ∈ Ioo 0 b) :
      EqOn (S.energy f s) (T.energyDensity S.ρ s) (Ioo 0 (π/S.ν)) :=
    fun _ ht => (h.energy h₀ h₁ ⟨hs.1,by linarith [hs.2,S.radius_pos]⟩ ht).symm
  have eq' : EqOn (fun s => ∫ θ in (0:ℝ)..(π/S.ν), S.energy f s θ)
      (fun s => ∫ θ in (0:ℝ)..(π/S.ν), T.energyDensity S.ρ s θ) (Ioo 0 b) :=
    fun s hs => BesselSector.integral_eq T.width_pos.le (eq s hs)
  exact ⟨fun s hs => BesselSector.integrable_transfer T.width_pos.le (eq s hs) (ha s hs),
    BesselSector.integrable_transfer hb.le eq' hb'', (BesselSector.integral_eq hb.le eq').symm.trans_le hc⟩

end Polygon.Capacity.Dirichlet
