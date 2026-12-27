import Polygon.OrbitHexWaveEnergy

/-! Differentiation of the weighted energy along a strong solution with
values in the Dirichlet energy space. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real Filter Topology MeasureTheory Capacity.Dirichlet Tail.Physical
open scoped RealInnerProductSpace

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {f : Plane → ℝ} (B : Multiplier f) {K : Body}

def energy (u v : ℝ → H K) (t : ℝ) :=
  mass B (embed K (v t)) + potential B (grad K (u t))

structure Solution (u v w : ℝ → H K) : Prop where
  velocity : ∀ t, HasDerivAt u (v t) t
  acceleration : ∀ t, HasDerivAt v (w t) t
  equation : ∀ t z, ⟪embed K (w t),embed K z⟫ + ⟪u t,z⟫ = 0

variable {u v w : ℝ → H K} (hf : Trials.Smooth f) (S : Solution u v w)

private lemma compose {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → E} {v : E} {t : ℝ}
    (L : E →L[ℝ] F) (hu : HasDerivAt u v t) :
    HasDerivAt (fun x => L (u x)) (L v) t :=
  L.hasFDerivAt.comp_hasDerivAt t hu

include hf S in
theorem variation (t : ℝ) :
    HasDerivAt (energy B u v)
      (-2 * ⟪grad K (u t),B.deriv (embed K (v t))⟫) t := by
  obtain ⟨z,hz,hg⟩ := test B hf (v t)
  have hw : ⟪embed K (w t),embed K z⟫ + ⟪grad K (u t),grad K z⟫ = 0 := S.equation t z
  rw [hz,hg,inner_add_right] at hw
  have hu : HasDerivAt (fun x => grad K (u x)) (grad K (v t)) t :=
    @compose (H K) Vec _ (domain K K).normedSpace _ _ _ _ _ (grad K) (S.velocity t)
  have hv : HasDerivAt (fun x => embed K (v x)) (embed K (w t)) t :=
    @compose (H K) Sca _ (domain K K).normedSpace _ _ _ _ _ (embed K) (S.acceleration t)
  have h1 := hv.inner ℝ ((value B).hasFDerivAt.comp_hasDerivAt t hv)
  have h2 := hu.inner ℝ ((field B).hasFDerivAt.comp_hasDerivAt t hu)
  convert h1.add h2 using 1 <;> first | rfl | skip
  simp only [Function.comp_apply]
  rw [value_symm B (embed K (v t)),field_symm B (grad K (v t))]
  linarith

lemma exponential {e g : ℝ → ℝ} {a : ℝ} (he : ∀ t, HasDerivAt e (g t) t)
    (hg : ∀ t, g t ≤ a * e t) {t : ℝ} (ht : 0 ≤ t) :
    e t ≤ Real.exp (a*t) * e 0 := by
  let m := fun s => Real.exp (-(a*s)) * e s
  have hd (s : ℝ) : HasDerivAt m (Real.exp (-(a*s)) * (g s - a*e s)) s := by
    convert (((hasDerivAt_id' s).const_mul a).neg.exp.mul (he s)) using 1 <;>
      first | rfl | (simp only [Pi.neg_apply];ring)
  have ha : AntitoneOn m Set.univ := by
    refine antitoneOn_of_deriv_nonpos convex_univ
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) ?_
    intro s _
    rw [(hd s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hg s))
  have h := ha (Set.mem_univ 0) (Set.mem_univ t) ht
  simp only [m,mul_zero,Real.exp_zero,inv_one,one_mul,Real.exp_neg] at h
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h

include hf S in
theorem velocity_growth {a : ℝ} (ha : 0 ≤ a) (hw : ∀ x, 0 ≤ 1+f x)
    (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ a * (1+f x)) (hu : u 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    mass B (embed K (v t)) ≤ Real.exp (a*t) * mass B (embed K (v 0)) := by
  have h := exponential (variation B hf S)
    (fun s => flux B ha hw hd (embed K (v s)) (grad K (u s))) ht
  have hz : energy B u v 0 = mass B (embed K (v 0)) := by
    simp only [energy,hu,map_zero,potential,inner_zero_left,add_zero]
  rw [hz] at h
  exact (le_add_of_nonneg_right (potential_nonneg B hw (grad K (u t)))).trans h

end Polygon.Hexagon.Packet.Energy
