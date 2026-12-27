import Polygon.OrbitHexWaveSommerfeldAnnulusSchur

/-! Passing from two physical masks to the corresponding compressed operator. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set MeasureTheory Tail CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window

structure Mask (u : FilterMask) : Prop where
  meas : Measurable u.f
  bound : ∀ x, ‖u.f x‖ ≤ 1

def tint (u : FilterMask) (K : SpatialKernel) (v : FilterMask) : SpatialKernel :=
  fun x y => u.f x * K x y * v.f y

variable {u v : FilterMask} {K : SpatialKernel} {A : Operators Ambient}

lemma tint_bound (hu : Mask u) (hv : Mask v) (K : SpatialKernel) (x y : Plane) :
    ‖tint u K v x y‖ ≤ ‖K x y‖ := by
  rw [tint,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (hv.bound y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hu.bound x))

lemma tint_control (hu : Mask u) (hv : Mask v) (hk : Controlled K) :
    Controlled (tint u K v) := by
  obtain ⟨g,f,hg,hf,hb⟩ := hk.2
  exact ⟨((hu.meas.comp measurable_fst).mul hk.1).mul (hv.meas.comp measurable_snd),
    g,f,hg,hf,fun x y => (tint_bound hu hv K x y).trans (hb x y)⟩

lemma tint_acts (u v : FilterMask) (ha : Acts K A) :
    Acts (tint u K v) (u.multiplier * A * v.multiplier) := by
  intro f
  filter_upwards [u.clip_ae (A (v.multiplier f)),ha (v.multiplier f)] with x hx he
  refine hx.trans ?_
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [v.clip_ae f] with y hy
  change u.f x * (K x y * v.clip f y) = tint u K v x y * f y
  rw [hy,tint]
  ring

def gate (u : FilterMask) (K : SpatialKernel) : SpatialKernel :=
  fun x y => u.f x * K x y

lemma gate_bound (hu : Mask u) (K : SpatialKernel) (x y : Plane) :
    ‖gate u K x y‖ ≤ ‖K x y‖ := by
  rw [gate,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu.bound x)

lemma gate_control (hu : Mask u) (hk : Controlled K) :
    Controlled (gate u K) := by
  obtain ⟨g,f,hg,hf,hb⟩ := hk.2
  exact ⟨(hu.meas.comp measurable_fst).mul hk.1,
    g,f,hg,hf,fun x y => (gate_bound hu K x y).trans (hb x y)⟩

lemma gate_acts (u : FilterMask) (ha : Acts K A) :
    Acts (gate u K) (u.multiplier * A) := by
  intro f
  filter_upwards [u.clip_ae (A f),ha f] with x hx he
  refine hx.trans ?_
  rw [he,← integral_const_mul]
  simp only [gate,mul_assoc]

variable {δ R h T C a b b' : ℝ} {F : Plane → Plane}

structure Spread (F : Plane → Plane) (δ R h T C : ℝ) (K : SpatialKernel) : Prop where
  preserve : MeasurePreserving F volume volume
  embed : MeasurableEmbedding F
  gap : δ ∈ Ioo (0:ℝ) π
  radius : 0 < R
  step : h ∈ Ioc (0:ℝ) 1
  cost : 0 < C
  active : ∀ x y, K x y ≠ 0 → F x ∈ Sector.cone δ ∧ F y ∈ Sector.cone δ ∧
      ‖F x‖ ≤ R ∧ ‖F y‖ ≤ R ∧
      ‖K x y‖ ≤ C * (1 + Angle.Sommerfeld.cauchy h (‖F x‖ + ‖F y‖ - T))

structure Slice (u : FilterMask) (F : Plane → Plane) (a b : ℝ) : Prop extends Mask u where
  window : ∀ x, u.f x ≠ 0 → Sector.azimuth (F x) ∈ Icc (b-a) (b+a)

lemma Spread.cut (H : Spread F δ R h T C K) (ha : 0 < a)
    (hu : Slice u F a b) (hv : Slice v F a b') :
    Clipped F δ R a b b' h T C (tint u K v) := by
  refine ⟨H.preserve,H.embed,H.gap,H.radius,ha,H.step,H.cost,fun x y hxy => ?_⟩
  have h₀ := left_ne_zero_of_mul hxy
  obtain ⟨hx,hy,hr,hs,hb⟩ := H.active x y (right_ne_zero_of_mul h₀)
  exact ⟨⟨⟨hx,by simpa [Metric.mem_closedBall] using hr⟩,hu.window x (left_ne_zero_of_mul h₀)⟩,
    ⟨⟨hy,by simpa [Metric.mem_closedBall] using hs⟩,hv.window y (right_ne_zero_of_mul hxy)⟩,
    (tint_bound hu.toMask hv.toMask K x y).trans hb⟩

lemma Spread.whole (H : Spread F δ R h T C K) :
    Clipped F δ R π 0 0 h T C K := by
  refine ⟨H.preserve,H.embed,H.gap,H.radius,pi_pos,H.step,H.cost,fun x y hxy => ?_⟩
  obtain ⟨hx,hy,hr,hs,hb⟩ := H.active x y hxy
  have hw (x : Plane) : Sector.azimuth x ∈ Icc (0-π) (0+π) := by
    rw [zero_sub,zero_add,Sector.azimuth]
    exact ⟨(neg_nonpos.mpr pi_pos.le).trans (arccos_nonneg _),arccos_le_pi _⟩
  exact ⟨⟨⟨hx,by simpa [Metric.mem_closedBall] using hr⟩,hw _⟩,
    ⟨⟨hy,by simpa [Metric.mem_closedBall] using hs⟩,hw _⟩,hb⟩

end Polygon.Transfer.NormalForm.Sectors.Annulus

