import Polygon.OrbitWordParamConeJetSupports

/-! # Full smooth symbol on both adjacent compact sampling supports -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}

variable {X Y : Set Plane} {V : Bool → Set Rays} {T d : ℝ} {W : Slab}

lemma wallReading_lead {u : SceneDomain N} (hu : Inside (siteScene i u)) :
    W.initial (wallReading i false u) - W.initial (wallReading i true u) = vertexLead W i u := by
  unfold wallReading
  rw [Function.comp_apply,Function.comp_apply,signedReads_eq hu,signedReads_eq hu]
  exact siteScene_front W u

lemma wallReading_exact {u : SceneDomain N} (hu : Inside (siteScene i u)) (h p t : ℝ) :
    wallKernel W i u.1 u.2.1 u.2.2 h p t =
      W.lagged (wallReading i false u) h p t - W.lagged (wallReading i true u) h p t := by
  rw [wallReading_eq hu,wallReading_eq hu]
  exact Sector.Test.weak_pair_split _ hu.1 hu.2.1 hu.2.2

theorem supportBox_symbol (hn : 3 ≤ N) (hX : IsCompact X) (hY : IsCompact Y)
    (hv : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo)
    (he : ∀ᶠ z in 𝓝 (0:space N), ∀ x ∈ X, ∀ y ∈ Y,
      ∀ b, readings i x y z b ∈ V b) :
    ∃ (a : ℝ) (A : ℕ → SceneDomain N → ℂ) (R : ℕ → ℝ → SceneDomain N → ℂ),
      0 < a ∧ (∀ k, Jet.Uniform (closure (supportBox i X Y a)) (fun _ => A k)) ∧
      (∀ k, Jet.Uniform (closure (supportBox i X Y a)) (R k)) ∧
      (∀ u ∈ supportBox i X Y a, A 0 u = vertexLead W i u) ∧
      ∀ k u, u ∈ supportBox i X Y a → ∀ h p t : ℝ, p/h ≠ 0 →
        wallError W i A k h p t u = Jet.scaled (R k) k (p/h) u := by
  obtain ⟨a,ha,hp,hs⟩ := supportBox_legal hn hX hY hv he
  have hc := supportBox_compact (i:=i) (a:=a) hX hY
  obtain ⟨A,R,hA,hf,hr,h⟩ := strict_retarded_pair hv hw hc hp hs (fun _ _ => rfl)
  refine ⟨a,A,R,ha,fun k => Jet.fixed hc (hf k),hr,?_,?_⟩
  · intro u hu
    rw [hA]
    exact wallReading_lead hu.2
  intro k u hu h' p t hq
  have hl : arrival (wallReading i) u = cornerTime u.1 i u.2.1 u.2.2 :=
    siteScene_length u
  rw [wallError,wallReading_exact hu.2,h k u (subset_closure hu) h' p t hq,hl,
    inv_mul_cancel_left₀ (show phase (p/h'*(cornerTime u.1 i u.2.1 u.2.2-t)) ≠ 0 from
      Complex.exp_ne_zero _),add_sub_cancel_left]
  rfl

end Polygon.Transfer.NormalForm.Sectors
