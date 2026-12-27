import Polygon.OrbitHexWaveSommerfeldRecover

/-! A kernel tested on compactly supported observations suffices to
identify an ambient operator. This construction uses only the scalar
time profile in each spatial pairing. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory CornerRate.Angle.Sommerfeld Tail Transfer

lemma separate {x y : Ambient}
    (h : ∀ g : Ambient, Integrable g volume → observer g x = observer g y) : x = y := by
  have hz : (x-y : Ambient) = 0 := by
    have he : ∀ᵐ p ∂volume, (x-y) p = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((Lp.memLp (x-y)).locallyIntegrable (by norm_num))
      intro f hf hs
      let g := fun p : Plane => f p • (1:ℂ)
      have hc : Continuous g := hf.continuous.smul continuous_const
      have hg : HasCompactSupport g := hs.smul_right
      have hv : MemLp g 2 volume := hc.memLp_of_hasCompactSupport hg
      let v := hv.toLp g
      have hi : Integrable v volume := (hc.integrable_of_hasCompactSupport hg).congr hv.coeFn_toLp.symm
      have hh : observer v (x-y) = 0 := by rw [map_sub,h v hi,sub_self]
      rw [observer_apply] at hh
      refine Eq.trans (integral_congr_ae ?_) hh
      filter_upwards [hv.coeFn_toLp] with p hp
      change f p • (x-y) p = hv.toLp g p * (x-y) p
      rw [hp]
      simp [g,Complex.real_smul]
    apply Lp.ext
    exact EventuallyEq.trans he (Lp.coeFn_zero ℂ 2 volume).symm
  exact sub_eq_zero.mp hz

def Represents (B : Ambient → Ambient → ℂ) (P : Operators Ambient) :=
  ∀ v g : Ambient, Integrable g volume → observer g (P v) = B v g

lemma Represents.unique {B : Ambient → Ambient → ℂ} {P Q : Operators Ambient}
    (h : Represents B P) (k : Represents B Q) : P = Q := by
  apply ContinuousLinearMap.ext
  intro v
  exact separate fun g hg => (h v g hg).trans (k v g hg).symm

open scoped Classical in
def realize (B : Ambient → Ambient → ℂ) : Operators Ambient :=
  if h : ∃ P : Operators Ambient, Represents B P then Classical.choose h else 0

lemma Represents.realized {B : Ambient → Ambient → ℂ} {P : Operators Ambient}
    (h : Represents B P) : realize B = P := by
  have he : ∃ Q : Operators Ambient, Represents B Q := ⟨P,h⟩
  rw [realize,dif_pos he]
  exact Represents.unique he.choose_spec h

def pairedWindow (B : Ambient → Ambient → ℝ → ℂ) {D : Cutoff} (hD : Away D)
    (h δ t : ℝ) (v g : Ambient) :=
  ∫ τ in near h δ, signal hD τ * cosineTrace (B v g) (t+2*π*h*τ)

theorem realize_window (S : Region) {m : FilterMask} {c : Plane} {r δ : ℝ}
    (hm : m.InBall c r) (hr : 0 < r) {B : Ambient → Ambient → ℝ → ℂ}
    (he : ∀ v g : Ambient, Integrable g volume →
      B v g =ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => observer g (anti (fun s => S.wave m s v) t))
    (hd : 0 < δ) {D : Cutoff} (hD : Away D) (h t : ℝ) :
    realize (pairedWindow B hD h δ t) = S.window m hD h δ t := by
  apply Represents.realized
  exact fun v g hg => S.observe_window hm hr v (observer g) (he v g hg) hd hD h t

end Polygon.Hexagon.Packet.Spectral.Region
