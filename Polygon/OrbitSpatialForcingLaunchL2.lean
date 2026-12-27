import Polygon.OrbitSpatialForcingPoint
import Polygon.OrbitSpatialForcingScalar
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail
open scoped SchwartzMap
variable {C : Cutoff} {h b α : ℝ}
lemma weighted_pair (hc : Away C) (h : ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hb : ∀ t : ℝ, ‖f t‖ ≤ b) :
    Integrable (fun τ => signal hc τ * (f (2*π*h*τ) + f (-(2*π*h*τ)))) := by
  apply ((signal hc).integrable.norm.mul_const (b+b)).mono'
  · exact ((signal hc).continuous.mul ((hf.comp (show Continuous (fun τ => 2*π*h*τ)
      by fun_prop)).add (hf.comp (show Continuous (fun τ => -(2*π*h*τ)) by fun_prop)))).aestronglyMeasurable
  filter_upwards with τ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hb _) (hb _))) (norm_nonneg _)

lemma fixed_gap (hr : 0 < r) (x ξ y : Plane) (d : Data)
    (hs : |s| ≤ r/8) (hα : 0 ≤ α)
    (he : r/8 ≤ dist y (center x ξ s) → ‖d.field s y‖ ≤ α) :
    let w := tube x ξ r hr
    ‖w.a 0 y * d.field s y - w.pos d s y‖ ≤ α+α := by
  intro w
  rw [Windowed.pos]
  by_cases ht : r/8 ≤ dist y (center x ξ s)
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (tube_unit hr x ξ y 0)).trans (he ht)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (tube_unit hr x ξ y s)).trans (he ht)
  have hd := drift_dist x ξ s 0
  rw [sub_zero] at hd
  have h₁ : dist y (center x ξ 0) < r/4 := by
    linarith [dist_triangle y (center x ξ s) (center x ξ 0)]
  unfold w
  rw [(tube_inner x ξ hr 0 h₁).1,(tube_inner x ξ hr s (p:=y) (by linarith)).1,sub_self,norm_zero]
  exact add_nonneg hα hα

set_option maxHeartbeats 450000 in
theorem launch (hc : Away C) (hr : 0 < r) (x ξ y : Plane)
    (g : 𝓢(Plane,ℂ)) (hh : 0 < h) (hb : 0 < b) (hα : 0 ≤ α)
    (he : ∀ s : ℝ, |s| ≤ b/8 → b/8 ≤ dist y (center x ξ s) →
      ‖(seed hr g hh x ξ).field s y‖ ≤ α) :
    let d := seed hr g hh x ξ
    let w := tube x ξ b hb
    let L := ∫ ζ, ‖d.F ζ‖
    ‖w.pos (bandSeed hr hc g hh x ξ) 0 y -
      ∫ τ in near h b, signal hc τ * (w.pos d (2*π*h*τ) y + w.pos d (-(2*π*h*τ)) y)‖ ≤
      signalMass hc * (α+α+(α+α)) + signalTail hc h (b/8) * (L+L+(L+L)) := by
  intro d w L
  have hc' : Continuous (fun s : ℝ => (s,y)) := by fun_prop
  let f := fun s => w.a 0 y * d.field s y
  let k := fun s => w.pos d s y
  have hf : Continuous f := by
    apply Continuous.mul continuous_const
    simpa only [Function.comp_def,Function.uncurry] using d.joint.comp hc'
  have hk : Continuous k := by
    simpa only [Function.comp_def,Function.uncurry,k,Windowed.pos] using! (w.ha.mul d.joint).comp hc'
  have h₁ (s : ℝ) : ‖f s‖ ≤ L := by
    unfold f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (tube_unit hb x ξ y 0)).trans (d.field_bound _ _)
  have h₂ (s : ℝ) : ‖k s‖ ≤ L := by
    unfold k
    rw [Windowed.pos,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (tube_unit hb x ξ y s)).trans (d.field_bound _ _)
  have hl : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  have h₀ : w.pos (bandSeed hr hc g hh x ξ) 0 y =
      ∫ τ, signal hc τ * (f (2*π*h*τ) + f (-(2*π*h*τ))) := by
    rw [Windowed.pos,← band_inversion hr hc g hh x ξ y,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with τ
    unfold f d
    ring
  rw [h₀]
  refine scalar_gap hc h b _ _ (weighted_pair hc h hf h₁)
    (weighted_pair hc h hk h₂).integrableOn hb.le (by positivity) (by positivity)
    (fun τ => (norm_add_le _ _).trans (add_le_add (h₁ _) (h₁ _)))
    (fun τ => (norm_add_le _ _).trans (add_le_add (h₂ _) (h₂ _))) ?_
  intro τ hτ
  change |2*π*h*τ| < b/8 at hτ
  have hn := (abs_neg _).le.trans hτ.le
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add
    (fixed_gap hb x ξ y d hτ.le hα (he _ hτ.le))
    (fixed_gap hb x ξ y d hn hα (he _ hn)))

set_option maxHeartbeats 500000 in
theorem launch_L2 (hc : Away C) (hr : 0 < r) (x ξ : Plane)
    (g : 𝓢(Plane,ℂ)) (hh : 0 < h) (hb : 0 < b) (h₀ : b+b ≤ 1) (hα : 0 ≤ α)
    (he : ∀ s : ℝ, |s| ≤ b/8 → ∀ y : Plane, b/8 ≤ dist y (center x ξ s) →
      ‖(seed hr g hh x ξ).field s y‖ ≤ α) :
    let d := seed hr g hh x ξ
    let w := tube x ξ b hb
    let L := ∫ ζ, ‖d.F ζ‖
    ‖w.position (bandSeed hr hc g hh x ξ) 0 - planarFilter hc h b (w.position d)‖ ≤
      (signalMass hc * (α+α+(α+α)) + signalTail hc h (b/8) * (L+L+(L+L))) * √π := by
  intro d w L
  let f := w.position (bandSeed hr hc g hh x ξ) 0 - planarFilter hc h b (w.position d)
  let F (y : Plane) := w.pos (bandSeed hr hc g hh x ξ) 0 y -
    ∫ τ in near h b, signal hc τ * (w.pos d (2*π*h*τ) y + w.pos d (-(2*π*h*τ)) y)
  have hv : ⇑f =ᵐ[volume] F := by
    filter_upwards [Lp.coeFn_sub (w.position (bandSeed hr hc g hh x ξ) 0)
      (planarFilter hc h b (w.position d)),w.position_ae (bandSeed hr hc g hh x ξ) 0,
      planar_ae hc b h w d (fun s y => tube_unit hb x ξ y s)] with y h₁ h₂ h₃
    unfold f F
    rw [h₁,Pi.sub_apply,h₂,h₃]
  have hm : MemLp F 2 volume := (Lp.memLp f).ae_eq hv
  have hf : f = hm.toLp F := Lp.ext (hv.trans hm.coeFn_toLp.symm)
  have hu := launch hc hr x ξ x g hh hb hα (fun s hs => he s hs x)
  change ‖f‖ ≤ _
  rw [hf]
  refine disk_norm (x:=center x ξ 0) ((norm_nonneg _).trans hu) hm
    (fun y => launch hc hr x ξ y g hh hb hα (fun s hs => he s hs y)) ?_
  intro y hy
  rw [mem_closedBall,not_le] at hy
  have hz (t : ℝ) (ht : |t| ≤ b) (d : Data) : w.pos d t y = 0 := by
    have hdist := drift_dist x ξ t 0
    rw [sub_zero] at hdist
    have hn : y ∉ ball (center x ξ t) b := by
      rw [mem_ball,not_lt]
      linarith [dist_triangle y (center x ξ t) (center x ξ 0)]
    rw [Windowed.pos,show w.a t y = 0 from (tube_zero_out x ξ hb t hn).1,zero_mul]
  unfold F
  rw [hz 0 (by simpa using hb.le),zero_sub,neg_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (near_measurable h b)] with τ hτ
  change |2*π*h*τ| < b at hτ
  rw [hz _ hτ.le,hz _ ((abs_neg _).le.trans hτ.le),add_zero,mul_zero]
  rfl

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
