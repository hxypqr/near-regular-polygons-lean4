import Polygon.OrbitSpatialTerminalTest
import Polygon.OrbitSpatialCoherentGradient

/-! # Smooth averaging over translates of the unit disk -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open Tail Shear.Billiard.Angular
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


def diskBump : ContDiffBump (0:Plane) := ⟨1/2,1,by norm_num,by norm_num⟩

def diskWindow (u : Plane) : ℂ := diskBump.normed volume u

lemma diskWindow_mass : (∫ u, diskWindow u) = 1 := by
  simp only [diskWindow,integral_complex_ofReal,diskBump.integral_normed,Complex.ofReal_one]

lemma diskWindow_norm : (∫ u, ‖diskWindow u‖) = 1 := by
  have hs : ∀ u, ‖diskWindow u‖ = diskBump.normed volume u :=
    fun u => by rw [diskWindow,Complex.norm_real,Real.norm_of_nonneg (diskBump.nonneg_normed _)]
  simp only [hs,diskBump.integral_normed]

lemma diskWindow_integrable : Integrable diskWindow :=
  diskBump.integrable_normed.ofReal

lemma diskWindow_support : tsupport diskWindow ⊆ disk := by
  have hh : tsupport diskWindow ⊆ tsupport (diskBump.normed volume) :=
    closure_mono fun u hu h => hu (by simp [diskWindow,h])
  rw [ContDiffBump.tsupport_normed_eq] at hh
  exact hh

theorem diskWindow_jets (d : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ BallJets diskWindow d L := by
  have hs : ContDiff ℝ ∞ diskWindow := Complex.ofRealCLM.contDiff.comp diskBump.contDiff_normed
  have hb (j : ℕ) := (isCompact_closedBall (0:Plane) 1).exists_bound_of_continuousOn
    (hs.continuous_iteratedFDeriv (m:=j) (WithTop.coe_le_coe.mpr le_top)).continuousOn
  choose B hB using hb
  obtain ⟨L,hL⟩ := ((Set.finite_Iic d).image B).bddAbove
  exact ⟨max L 0,le_max_right _ _,hs,diskWindow_support,fun j hj x hx =>
    (hB j x hx).trans ((hL ⟨j,hj,rfl⟩).trans (le_max_left _ _))⟩

def diskPiece (a : Plane → ℂ) (y u : Plane) := a (y+u) * diskWindow u

lemma diskPiece_int (ha : Integrable a) :
    Integrable (Function.uncurry (diskPiece a)) (volume.prod volume) := by
  exact (measurePreserving_add_prod volume volume).integrable_comp_of_integrable
    (ha.mul_prod diskWindow_integrable)

lemma diskPiece_sum (ha : Integrable a) :
    (∫ y, ∫ u, diskPiece a y u) = ∫ u, a u := by
  rw [integral_integral_swap (diskPiece_int ha)]
  simp only [diskPiece,integral_mul_const,integral_add_right_eq_self,integral_const_mul,
    diskWindow_mass,mul_one]

end Polygon.Transfer.NormalForm.Sectors.Coherent
