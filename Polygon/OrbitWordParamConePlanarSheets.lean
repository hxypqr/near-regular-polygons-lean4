import Polygon.OrbitWordParamConePlanarResidue
import Polygon.OrbitWordParamConeLight

/-! # Leading geometric sheets with smooth distance phase, before spatial integration -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Sector
variable {W : Slab}

def planeAmplitude (W : Slab) (D ξ : ℝ) : ℂ := W.planar D 1 ξ D

theorem planar_phase (W : Slab) (D h p T : ℝ) :
    W.planar D h p T = phase (p/h*(D-T)) * W.planeAmplitude D (p/h) := by
  let c := phase (p/h*(D-T))
  let J := W.test 1 (p/h) D
  have he : (W.test h p T).φ = fun x => c * J.φ x := by
    funext x
    dsimp only [J,test,c]
    rw [show p/h*(x-T) = p/h*(D-T) + p/h*(x-D) by ring,phase_add,div_one]
    ring
  rw [planeAmplitude,planar,planar,Sector.Test.action,Sector.Test.action,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Sector.Test.weight,Sector.Test.weight,he,deriv_const_mul _ (J.smooth.differentiable (by simp) x)]
  unfold c J
  ring

def planeSum (W : Slab) (A : Finset ℤ) (D : ℤ → ℝ) (h p t : ℝ) :=
  ∑ i ∈ A, phase (p/h*(D i-t)) * W.planeAmplitude (D i) (p/h)

lemma echoes_eq (W : Slab) (A : Finset ℤ) (x : Rays) (h p t : ℝ) :
    W.echoes A x h p t = W.planeSum A (distanceAt x) h p t := by
  simp only [echoes,planeSum,planar_phase]

def planePair (W : Slab) (A : Bool → Finset ℤ) (D : Bool → ℤ → ℝ) (h p t : ℝ) :=
  W.planeSum (A false) (D false) h p t - W.planeSum (A true) (D true) h p t

def planeList (x : Bool → Rays) (T : ℝ) := fun e => arrivals (x e) T

def PlaneError (W : Slab) (A : Bool → Finset ℤ) (U : Bool → Set Rays) :=
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioo (0:ℝ) π, ∀ x ∈ Sector.cone δ, ∀ y ∈ Sector.cone δ,
    (∀ e, physicalRays δ x y e ∈ U e) → ∀ h p t : ℝ,
      |p/h|^j * ‖(W.test h p t).weakKernel δ x y -
        W.planePair A (fun e => distanceAt (physicalRays δ x y e)) h p t‖ ≤ C

theorem planar_sheets {x : Bool → Rays}
    (hw : ∀ e, 0 < (x e).1.1) (hπ : ∀ e, (x e).1.1 < π)
    (hr : ∀ e, 0 < (x e).2.1) (hs : ∀ e, 0 < (x e).2.2)
    (hT : 0 < T) (ht : ∀ e, (x e).2.1+(x e).2.2 ≠ T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Bool → Set Rays, (∀ e, U e ∈ 𝓝 (x e)) ∧
      (∀ e, ∀ z ∈ U e, ∀ i ∈ planeList x T e, visible z i ∧ T/2 < distanceAt z i ∧
        distanceAt z i < 2*T ∧ ContDiffAt ℝ ∞ (fun y => distanceAt y i) z) ∧
      ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ → W.PlaneError (planeList x T) U := by
  choose d hd U hU hu h using fun e => planar_sheet (hw e) (hπ e) (hr e) (hs e) hT (ht e)
  let ρ := min (d true) (d false)
  have hρ : 0 < ρ := lt_min (hd _) (hd _)
  have he (e : Bool) : ρ ≤ d e := by cases e;exact min_le_right ..;exact min_le_left ..
  refine ⟨ρ,hρ,U,hU,?_,fun W hl hh j => ?_⟩
  · intro e z hz i hi
    obtain ⟨hv,h₁,h₂⟩ := hu e z hz i hi
    exact ⟨hv,h₁,h₂,distance_smooth z i ((half_pos hT).trans h₁)⟩
  have H e := h e W (by linarith [he e]) (by linarith [he e]) j
  obtain ⟨C,hC,hc⟩ := H false
  obtain ⟨B,hB,hb⟩ := H true
  refine ⟨C+B,by positivity,fun δ hd x hx y hy hv t p u => ?_⟩
  rw [Sector.Test.weak_pair_split _ hd hx hy,planePair,sub_sub_sub_comm,←echoes_eq,←echoes_eq]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ |p/t|^j)).trans ?_
  rw [mul_add]
  exact add_le_add (hc _ (hv false) t p u) (hb _ (hv true) t p u)

end Slab


end Polygon.Transfer.NormalForm.Cone
