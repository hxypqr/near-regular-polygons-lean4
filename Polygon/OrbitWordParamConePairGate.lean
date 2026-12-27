import Polygon.OrbitWordParamConeFixedGate
import Polygon.OrbitWordParamConeJoint

/-! # Two physical sheets from one test in the actual wave time variable -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open CornerRate.Sector
namespace Slab

lemma fixed_pair {u : Bool → Angle} (hu : ∀ e, Legal (u e)) (hr : 0 < r) (hs : 0 < s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Slab) (g : Bool → Gate) (U : Bool → Set Rays),
      W.Supported ∧ r+s-ε < W.lo ∧ W.hi < r+s+ε ∧
      ∀ e, U e ∈ 𝓝 ((u e,(r,s)) : Rays) ∧ W.Fits (g e) (U e) := by
  choose g L hL h using fun e => fixed (hu e) hr hs
  let d := min ε (min (g false).d (g true).d)
  have hd : 0 < d := lt_min hε (lt_min (g false).pos (g true).pos)
  have he : d ≤ ε := min_le_left ..
  have hg (e : Bool) : d ≤ (g e).d := by
    cases e
    · exact (min_le_right ..).trans (min_le_left ..)
    · exact (min_le_right ..).trans (min_le_right ..)
  obtain ⟨W,hW,hl,hd₁,hd₂,hw⟩ := localize (add_pos hr hs)
    (max_lt (hL false) (hL true)) hd
  have hh (e : Bool) : L e < W.lo := by cases e; exact (max_lt_iff.mp hl).1;exact (max_lt_iff.mp hl).2
  choose U hU hF using fun e => h e W hW (hh e) (hd₂.trans_le (add_le_add_right (hg e) _)) hw
  exact ⟨W,g,U,hW,by linarith,by linarith,fun e => ⟨hU e,hF e⟩⟩

end Slab

lemma Gate.moving_swap (g : Gate) (θ : Angle) (r s h p : ℝ) :
    g.moving θ r s h p = g.moving θ s r h p := by
  have he (t : ℝ) : Front.offset r s t = Front.offset s r t := by unfold Front.offset;ring
  have hk (v : ℝ) : sample (θ,(r,s),v) = sample (θ,(s,r),v) := by
    funext t
    simp only [sample,he]
  simp only [Gate.moving,hk]

def physicalRays (δ : ℝ) (x y : Plane) (e : Bool) : Rays :=
  ((π-δ,signedAngle (azimuth x) (azimuth y) e), (‖x‖,‖y‖))

lemma profile_front (g : Gate) (δ : ℝ) (x y : Plane) (e : Bool) (h p T : ℝ) :
    (↑(2*π*h):ℂ)⁻¹ * profile g (physicalRays δ x y e) h p T =
      Sectors.front g e δ x y h p T := by
  unfold profile Sectors.front physicalRays
  dsimp only
  rw [←mul_assoc,Gate.moving_swap g _ ‖x‖ ‖y‖,mul_comm ‖x‖ ‖y‖]

namespace Slab

def pairProfile (g : Bool → Gate) (δ : ℝ) (x y : Plane) (h p T : ℝ) :=
  profile (g false) (physicalRays δ x y false) h p T -
  profile (g true) (physicalRays δ x y true) h p T

theorem pair_bound {W : Slab} {g : Bool → Gate} {U : Bool → Set Rays}
    (hF : ∀ e, W.Fits (g e) (U e)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioo (0:ℝ) π, ∀ x ∈ Sector.cone δ, ∀ y ∈ Sector.cone δ,
      (∀ e, physicalRays δ x y e ∈ U e) → ∀ h p T : ℝ,
      |p/h|^j * ‖(W.test h p T).weakKernel δ x y - pairProfile g δ x y h p T‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := (hF false).compare j
  obtain ⟨B,hB,hb⟩ := (hF true).compare j
  refine ⟨C+B,by positivity,fun δ hd x hx y hy hU h p T => ?_⟩
  rw [Test.weak_pair_split _ hd hx hy,pairProfile,sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ |p/h|^j)).trans ?_
  rw [mul_add]
  exact add_le_add (hc _ (hU false) h p T) (hb _ (hU true) h p T)

end Slab


end Polygon.Transfer.NormalForm.Cone
