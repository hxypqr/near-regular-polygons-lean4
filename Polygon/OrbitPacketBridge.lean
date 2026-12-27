import Polygon.OrbitSpatialFamilyPassage
import Polygon.OrbitSpatialFamilyGateSeam
import Polygon.OrbitSpatialTerminalPair

/-! # From the signed physical chart to the coherent frame

An interior launch need not have an interior *chart*. The disk on which
the initial window is supported suffices to make the odd image exact.
Conjugating a complex profile changes the momentum sign as well. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open Real Filter Topology Set MeasureTheory OrbitMark Hexagon.Packet Hexagon.Packet.Spectral
open Evolution Moving Shear.Billiard Shear.Billiard.Angular
open scoped SchwartzMap ContDiff InnerProductSpace ComplexConjugate
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {h r : ℝ}
  {x ξ p v : Plane} {c : List (Fin n)} {j : Option (Fin n)}

def InteriorPacket (K : Body) (h : ℝ) (x : Plane) : Prop :=
  ∀ y ∈ disk, x + √h • y ∈ interior K.pts

lemma InteriorPacket.center (hx : InteriorPacket K h x) : x ∈ interior K.pts := by
  simpa using hx 0 (by simp [disk])

namespace Profile
variable (G : Profile)

def asSchwartz (hf : ContDiff ℝ ∞ G.g) (hg : Function.support G.g ⊆ Metric.ball 0 1) :
    𝓢(Plane,ℂ) :=
  HasCompactSupport.toSchwartzMap
    ((isCompact_closedBall (0:Plane) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (hg.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)) hf

theorem mirror_scaled (hh : 0 < h) (x ξ : Plane) :
    mirrorWave ((G.reverse.dilate hh).scaled h x ξ) = (G.dilate hh).scaled h x (-ξ) := by
  apply Lp.ext
  filter_upwards [mirror_ae ((G.reverse.dilate hh).scaled h x ξ),
    ((G.reverse.dilate hh).wave_mem x ((2*π*h)⁻¹ • ξ)).coeFn_toLp,
    ((G.dilate hh).wave_mem x ((2*π*h)⁻¹ • (-ξ))).coeFn_toLp] with p hr h₁ h₂
  rw [hr,scaled,scaled,packet,packet,h₁,h₂]
  simp only [wave,dilate,reverse,smul_neg,inner_neg_right,neg_neg,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply]
  rw [Real.fourierChar_apply,Real.fourierChar_apply,←Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  simp

lemma scaled_interior (hg : Function.support G.g ⊆ Metric.ball 0 1) (hh : 0 < h)
    (hx : InteriorPacket K h x) (ξ : Plane) :
    ∀ᵐ y ∂volume, (G.dilate hh).scaled h x ξ y ≠ 0 → y ∈ interior K.pts := by
  filter_upwards [((G.dilate hh).wave_mem x ((2*π*h)⁻¹ • ξ)).coeFn_toLp] with y hy hn
  rw [scaled,packet,hy] at hn
  have hu : (√h)⁻¹ • (y-x) ∈ disk := by
    apply Metric.ball_subset_closedBall
    apply hg
    intro hz
    exact hn (by simp [wave,dilate,hz])
  simpa [smul_inv_smul₀ (Real.sqrt_pos.mpr hh).ne'] using hx _ hu

theorem view_scaled (hg : Function.support G.g ⊆ Metric.ball 0 1) (hh : 0 < h)
    (H : Arena z K) (hx : InteriorPacket K h x)
    (J : Lift z K x ξ c p v) (hr : 0 < r) (hj : diskChart z K p r j) :
    view K z c j ((G.dilate hh).scaled h x ξ) = (G.dilate hh).scaled h x ξ := by
  have hp : p = x := by
    have he : Shear.Path.iso z c p = x := by
      simpa only [Ray.line,zero_smul,add_zero] using J.line_eq 0
    have hl := J.length
    cases c with
    | nil => exact he
    | cons a l =>
      have hnil : l = [] := by simpa using hl
      subst l
      change reflectSide a z p = x at he
      have hmid : (2:ℝ)⁻¹ • point a z + (2:ℝ)⁻¹ • point (a+1) z ∈ edge z a :=
        ⟨(2:ℝ)⁻¹,(2:ℝ)⁻¹,by norm_num,by norm_num,by norm_num,rfl⟩
      have hh' := (H.strict _).mp hx.center a
      rw [← he,H.mirror_face hmid] at hh'
      linarith [(H.inside _).mp J.start.1 a]
  subst p
  have hf := G.scaled_interior hg hh hx ξ
  rw [(view_from_fold H (interior_subset hx.center) J hr hj hj _).2.2,
    hj.fold_supported H (hf.mono fun _ h' h'' => interior_subset (h' h''))]
  apply Lp.ext
  filter_upwards [projected_ae K ((G.dilate hh).scaled h x ξ),hf] with y hy h'
  exact hy.trans (by split <;> first | rfl | exact (not_ne_iff.mp (mt h' ‹_›)).symm)

end Profile
end Polygon.Transfer.NormalForm.Sectors.Coherent
