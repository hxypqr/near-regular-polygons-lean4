import Polygon.OrbitHexWaveSommerfeldObserver

/-! Exact recovery on all times, including zero, from an a.e. retarded
pairing. Taking the derivative of the primitive first avoids evaluating
a singular ray formula on exceptional time slices. -/
noncomputable section
namespace Polygon.CornerRate.Angle.Sommerfeld
open Real Filter Topology Set MeasureTheory

def representative (F : ℝ → ℂ) (t : ℝ) :=
  derivWithin (anti F) (Ici (0:ℝ)) t

def cosineTrace (F : ℝ → ℂ) (t : ℝ) :=
  derivWithin (representative F) (Ici (0:ℝ)) |t|

lemma representative_eq {F G : ℝ → ℂ} (hc : Continuous G)
    (he : F =ᵐ[volume.restrict (Ioi (0:ℝ))] G) :
    EqOn (representative F) G (Ici (0:ℝ)) := by
  have ha : EqOn (anti F) (anti G) (Ici (0:ℝ)) := by
    intro t ht
    rw [anti,anti,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self he)
  intro t ht
  rw [representative,derivWithin_congr ha (ha ht)]
  exact (anti_deriv hc t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ ht)

theorem cosineTrace_eq {F G f : ℝ → ℂ} (hg : ∀ t, HasDerivAt G (f t) t)
    (hf : ∀ t, f |t| = f t) (he : F =ᵐ[volume.restrict (Ioi (0:ℝ))] G) :
    cosineTrace F = f := by
  have hc := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hr := representative_eq hc he
  funext t
  have ht : |t| ∈ Ici (0:ℝ) := abs_nonneg t
  rw [cosineTrace,derivWithin_congr hr (hr ht)]
  exact ((hg |t|).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ ht)).trans (hf t)

end Polygon.CornerRate.Angle.Sommerfeld

namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory CornerRate.Angle.Sommerfeld Tail Transfer

variable (S : Region) {m : FilterMask} {r δ : ℝ} {c : Plane} {F : ℝ → ℂ}

theorem observe_cosine (hm : m.InBall c r) (hr : 0 < r) (v : Ambient) (L : Ambient →L[ℂ] ℂ)
    (he : F =ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => L (anti (fun s => S.wave m s v) t)) :
    cosineTrace F = fun t => L (S.wave m t v) := by
  refine cosineTrace_eq ?_ ?_ he
  · intro t
    exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (anti_deriv (S.wave_strong hm hr v) t)
  · intro t
    rw [S.wave_abs hm hr]

theorem observe_window (hm : m.InBall c r) (hr : 0 < r) (v : Ambient) (L : Ambient →L[ℂ] ℂ)
    (he : F =ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => L (anti (fun s => S.wave m s v) t))
    (hd : 0 < δ) {D : Cutoff} (hD : Away D) (h t : ℝ) :
    L (S.window m hD h δ t v) =
      ∫ τ in near h δ, signal hD τ * cosineTrace F (t+2*π*h*τ) := by
  have hi : Integrable (fun τ => signal hD τ • S.wave m (t + 2*π*h*τ) v) := by
    refine ((signal hD).integrable.norm.mul_const (2 * ‖v‖)).mono' ?_ ?_
    · exact ((signal hD).continuous.smul ((S.wave_strong hm hr v).comp
        (show Continuous (fun τ => t + 2*π*h*τ) by fun_prop))).aestronglyMeasurable
    · exact ae_of_all _ fun τ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (S.wave_bound hm hr _ v) (norm_nonneg _)
  rw [S.window_formula hm hr hd hD,← L.integral_comp_comm hi.integrableOn,
    S.observe_cosine hm hr v L he]
  apply integral_congr_ae
  filter_upwards with τ
  rw [map_smul,smul_eq_mul]

end Polygon.Hexagon.Packet.Spectral.Region
