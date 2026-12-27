import Polygon.OrbitTransfer

/-! # The semiclassical oscillatory band

The model band already includes the factor ρ^(-r/2). Multiplying it
back gives the cutoff in the actual spectral test. The free constants
record the fixed modulus and phase of the diffractive coefficient.
-/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Finset Module Tail OrbitMark OrbitFactor
open scoped ContDiff

structure Cutoff where
  band : Wave.Band
  smooth : ∀ ρ > 0, ContDiffAt ℝ ∞ band.weight ρ

namespace Cutoff
variable (C : Cutoff)

/-- The frequency cutoff χ, before the stationary-phase factor. -/
def chi (r : ℕ) (ρ : ℝ) := C.band.weight ρ * ρ ^ ((r:ℝ)/2)

lemma weight (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    C.chi r ρ * ρ ^ (-(r:ℝ)/2) = C.band.weight ρ := by
  rw [chi,mul_assoc,← Real.rpow_add hρ,show (r:ℝ)/2 + -r/2 = 0 by ring,
    Real.rpow_zero,mul_one]

def multiplier (r d : ℕ) (L amp phase h y : ℝ) :=
  amp * h ^ (1-(r:ℝ)/2) * C.chi r (h * √y) *
    cos (-L * √y + phase - (d:ℝ)*(π/2))

lemma smooth_multiplier (r d : ℕ) (L amp phase : ℝ) {h y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    ContDiffAt ℝ ∞ (C.multiplier r d L amp phase h) y := by
  have hs : ContDiffAt ℝ ∞ (fun x => h * √x) y :=
    contDiffAt_const.mul (Real.contDiffAt_sqrt hy.ne')
  have hz : 0 < h * √y := by positivity
  have hb := (C.smooth _ hz).comp y hs
  have hp := hs.rpow (g := fun _ => (r:ℝ)/2) contDiffAt_const hz.ne'
  have hc : ContDiffAt ℝ ∞ (fun x => cos (-L * √x + phase - (d:ℝ)*(π/2))) y :=
    (((contDiffAt_const.mul (Real.contDiffAt_sqrt hy.ne')).add contDiffAt_const).sub
      contDiffAt_const).cos
  exact (contDiffAt_const.mul (hb.mul hp)).mul hc

lemma high (r d : ℕ) (L amp phase : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ c : ℝ, ∀ y > c, C.multiplier r d L amp phase h y = 0 := by
  obtain ⟨b,hb⟩ := C.band.compact.isCompact.bddAbove
  obtain ⟨c,hc⟩ := eventually_atTop.mp
    ((Real.tendsto_sqrt_atTop.const_mul_atTop hh).eventually (eventually_gt_atTop b))
  refine ⟨c,fun y hy => ?_⟩
  have he : C.band.weight (h * √y) = 0 := by
    by_contra hne
    exact (hc y hy.le).not_ge (hb (subset_tsupport _ hne))
  simp only [multiplier,chi,he,zero_mul,mul_zero]

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

def trace (hn : 3 ≤ n) (hR : Regular n R) (r d : ℕ) (L amp phase h : ℝ) (x : space n) :=
  ∑' j, C.multiplier r d L amp phase h (roots hn hR j (h • x))

theorem bandTest (hn : 3 ≤ n) (hR : Regular n R) (r d : ℕ) (L amp phase : ℝ) :
    BandTest hn hR (C.trace hn hR r d L amp phase) := by
  filter_upwards [self_mem_nhdsWithin] with h hh
  obtain ⟨c,hc⟩ := C.high r d L amp phase (show 0 < h from hh)
  exact ⟨_,c,fun y hy => (C.smooth_multiplier r d L amp phase hh hy).of_le
    (WithTop.coe_le_coe.mpr le_top),hc,Eventually.of_forall fun _ => rfl⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {ι : Type} [Fintype ι]

theorem derive (Z : Contours hn hR J) (S : MarkedSeries hn hR) (A : Invariants n ι)
    {r d k : ℕ} {L amp phase : ℝ} {w : Fin k → ℝ} {ξ : Fin k → Dual ℝ ↥(space n)}
    (h : Wave.Estimates (C.trace hn hR r d L amp phase) w ξ C.band d (5+(r:ℝ)/2)) :
    Closing.Derivation n A.presentationMap (S.fullRow A) d (Wave.moment w ξ d) :=
  Experiment.derive ⟨k,w,ξ,_,C.band,_,h,C.bandTest hn hR r d L amp phase⟩ Z S A

end Cutoff
end Transfer
end Polygon
