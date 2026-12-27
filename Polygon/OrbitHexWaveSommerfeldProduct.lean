import Polygon.OrbitHexWaveSommerfeldFamily

/-! Products of spatial integral kernels. A factorized square-integrable
majorant suffices for pointwise convolution and the Fubini identity. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter

abbrev SpatialKernel := Plane → Plane → ℂ

def Controlled (k : SpatialKernel) : Prop :=
  Measurable (Function.uncurry k) ∧
    ∃ g h : Plane → ℝ, MemLp g 2 volume ∧ MemLp h 2 volume ∧
      ∀ x y, ‖k x y‖ ≤ g x * h y

def Acts (k : SpatialKernel) (A : Operators Ambient) : Prop :=
  ∀ v : Ambient, ∀ᵐ x ∂volume, A v x = ∫ y, k x y * v y

def contract (k l : SpatialKernel) : SpatialKernel :=
  fun x z => ∫ y, k x y * l y z

variable {k l : SpatialKernel} {A B : Operators Ambient}

lemma Controlled.row (hk : Controlled k) (x : Plane) : Measurable (k x) :=
  hk.1.comp (measurable_const.prodMk measurable_id)

lemma Controlled.col (hk : Controlled k) (y : Plane) : Measurable (fun x => k x y) :=
  hk.1.comp (measurable_id.prodMk measurable_const)

lemma Controlled.mul (hk : Controlled k) (hl : Controlled l) : Controlled (contract k l) := by
  refine ⟨?_,?_⟩
  · exact (StronglyMeasurable.integral_prod_right' (ν:=volume) ((hk.1.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hl.1.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable).measurable
  obtain ⟨g,h,hg,hh,h₁⟩ := hk.2
  obtain ⟨p,q,hp,hq,h₂⟩ := hl.2
  let d := ∫ y, h y * p y
  refine ⟨fun x => d * g x,q,hg.const_mul d,hq,fun x z => ?_⟩
  trans ∫ y, g x * (h y * p y) * q z
  · refine norm_integral_le_of_norm_le (((hh.integrable_mul hp).const_mul _).mul_const _) ?_
    filter_upwards with y
    rw [norm_mul,← mul_assoc,mul_assoc (g x * h y)]
    exact mul_le_mul (h₁ x y) (h₂ y z) (norm_nonneg _) ((norm_nonneg _).trans (h₁ x y))
  rw [integral_mul_const,integral_const_mul,mul_comm (g x)]

lemma Controlled.row_mem (hk : Controlled k) (x : Plane) : MemLp (k x) 2 volume := by
  obtain ⟨g,h,_,hh,hk'⟩ := hk.2
  exact (hh.const_mul (g x)).of_le (hk.row x).aestronglyMeasurable
    (Eventually.of_forall fun y => (hk' x y).trans (Real.le_norm_self _))

lemma Controlled.col_mem (hk : Controlled k) (y : Plane) :
    MemLp (fun x => k x y) 2 volume := by
  obtain ⟨g,h,hg,_,hk'⟩ := hk.2
  exact (hg.mul_const (h y)).of_le (hk.col y).aestronglyMeasurable
    (Eventually.of_forall fun x => (hk' x y).trans (Real.le_norm_self _))

theorem Controlled.fubini (hk : Controlled k) {f g : Plane → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hu : MemLp f 2 volume) (hv : MemLp g 2 volume) :
    (∫ x, f x * ∫ y, k x y * g y) = ∫ y, (∫ x, f x * k x y) * g y := by
  simp_rw [← integral_const_mul,← integral_mul_const,← mul_assoc]
  apply integral_integral_swap
  obtain ⟨p,q,hp,hq,h⟩ := hk.2
  refine ((hu.norm.integrable_mul hp).mul_prod (hq.integrable_mul hv.norm)).mono'
    (((hf.comp measurable_fst).mul hk.1).mul (hg.comp measurable_snd)).aestronglyMeasurable ?_
  filter_upwards with z
  change ‖f z.1 * k z.1 z.2 * g z.2‖ ≤ ‖f z.1‖ * p z.1 * (q z.2 * ‖g z.2‖)
  rw [norm_mul,norm_mul,← mul_assoc,mul_assoc ‖f z.1‖ (p z.1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg (f z.1)))
    (norm_nonneg (g z.2))

theorem Acts.mul (hk : Controlled k) (hl : Controlled l)
    (ha : Acts k A) (hb : Acts l B) : Acts (contract k l) (A * B) := by
  intro v
  filter_upwards [ha (B v)] with x hx
  refine hx.trans ((integral_congr_ae ?_).trans
    (hl.fubini (hk.row x) (Lp.stronglyMeasurable v).measurable (hk.row_mem x) (Lp.memLp v)))
  filter_upwards [hb v] with y hy using congrArg (k x y * ·) hy

end Polygon.Hexagon.Packet.Spectral.Window
