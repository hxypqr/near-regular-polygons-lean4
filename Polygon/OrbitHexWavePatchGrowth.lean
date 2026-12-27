import Polygon.OrbitHexWaveGrowth
import Polygon.OrbitHexWaveCut

/-! Exponential localization for displacement and gradient together.
Including the displacement costs a fixed extra unit in the exponent. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy.Patch
open Real Filter Topology MeasureTheory Capacity.Dirichlet Tail.Physical
open scoped RealInnerProductSpace

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

variable {K : Body} {u v w : ℝ → H K} {f : Plane → ℝ}
    (B : Multiplier f)

lemma mass_nonneg (hw : ∀ x, 0 ≤ 1 + f x) (z : Sca) : 0 ≤ mass B z := by
  rw [mass,L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [value_ae B z] with x hx
  rw [hx,Real.inner_apply]
  change (0:ℝ) ≤ z x * ((1 + f x) * z x)
  nlinarith [mul_nonneg (hw x) (sq_nonneg (z x))]

lemma scalar_prod (hw : ∀ x, 0 ≤ 1+f x) (z y : Sca) :
    2*⟪z,value B y⟫ ≤ mass B z + mass B y := by
  have h := mass_nonneg B hw (z-y)
  rw [mass,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,value_symm B y z] at h
  unfold mass
  linarith

lemma through {t : ℝ} {y : H K} (h : HasDerivAt u y t) :
    HasDerivAt (fun s => embed K (u s)) (embed K y) t := by
  have he {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
      (z : ℝ → E) (a : E) (hz : HasDerivAt z a t) :
      HasDerivAt (fun s => L (z s)) (L a) t := L.hasFDerivAt.comp_hasDerivAt t hz
  exact @he (H K) Sca _ (domain K K).normedSpace _ _ (embed K) u y h

def extended (u v : ℝ → H K) (s : ℝ) :=
  energy B u v s + mass B (embed K (u s))

lemma extended_zero (hu : u 0 = 0) : extended B u v 0 = mass B (embed K (v 0)) := by
  simp only [extended,energy,hu,map_zero,potential,mass,inner_zero_left,add_zero]

theorem growth (hf : Trials.Smooth f) (S : Solution u v w)
    {a : ℝ} (ha : 0 ≤ a) (hw : ∀ x, 0 ≤ 1+f x)
    (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ a * (1+f x)) (hu : u 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    mass B (embed K (u t)) + potential B (grad K (u t)) ≤
      exp ((a+1)*t) * mass B (embed K (v 0)) := by
  have hp (s : ℝ) := potential_nonneg B hw (grad K (u s))
  have hv (s : ℝ) := mass_nonneg B hw (embed K (v s))
  have h1 (s : ℝ) : HasDerivAt (extended B u v)
      (-2*⟪grad K (u s),B.deriv (embed K (v s))⟫ +
        2*⟪embed K (u s),value B (embed K (v s))⟫) s := by
    have h := through (S.velocity s)
    have hi := h.inner ℝ ((value B).hasFDerivAt.comp_hasDerivAt s h)
    convert (variation B hf S s).add hi using 1 <;> first | rfl | skip
    simp only [Function.comp_apply]
    rw [value_symm B (embed K (v s)),two_mul]
  rw [← extended_zero B hu]
  refine le_trans (b:=extended B u v t) ?_ (exponential h1 ?_ ht)
  · unfold extended energy
    linarith [hv t]
  · intro s
    have h2 := add_le_add (flux B ha hw hd (embed K (v s)) (grad K (u s)))
      (scalar_prod B hw (embed K (u s)) (embed K (v s)))
    unfold extended energy
    linarith [hp s,mul_nonneg ha (mass_nonneg B hw (embed K (u s)))]

end Polygon.Hexagon.Packet.Energy.Patch
