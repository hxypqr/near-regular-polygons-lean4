import Polygon.OrbitSpatialWaveDuhamel
import Polygon.OrbitHexWaveCosineStrong

/-! # Pairing the two directions of a forced wave
The two initial velocity terms cancel exactly before taking norms. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open Real Set Filter Topology
open scoped InnerProductSpace
variable {K : Body} {T t ε : ℝ} {u v g b c d : ℝ → Mass K}

lemma paired_start (F : Finset ℕ) (T : ℝ)
    (hu : b 0 = u 0) (hv : c 0 = -v 0) :
    probe F T u v 0 + probe F T b c 0 = partialWave F (doubleCos K T (u 0)) := by
  rw [probe,probe,partialWave,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (t : ℝ) : coeff K i (U K t (u 0)) =
      phase (-t*speed K i) * coeff K i (u 0) :=
    Window.diagonal_coord _ (U_basis K t) _ _
  have hadd (a b : Mass K) : coeff K i (a + b) = coeff K i a + coeff K i b :=
    inner_add_right ..
  have hneg : coeff K i (-v 0) = -coeff K i (v 0) := inner_neg_right ..
  rw [← add_smul,test,test,sub_zero,hu,hv,hneg,doubleCos,_root_.add_apply,hadd,he,he,
    ← free_phase (pos K i) T,← free_phase (pos K i) (-T)]
  congr 1
  simp only [fiber,neg_mul T,Real.cos_neg,Real.sin_neg,neg_div,Complex.ofReal_neg]
  ring

theorem Forced.paired (H : Forced K T u v g) (J : Forced K T b c d)
    (ht : 0 ≤ T) (hu : b 0 = u 0) (hv : c 0 = -v 0)
    (hg : ∀ s ∈ Icc (0:ℝ) T, ‖g s‖ ≤ ε) (hd : ∀ s ∈ Icc (0:ℝ) T, ‖d s‖ ≤ ε) :
    ‖u T + b T - doubleCos K T (u 0)‖ ≤ 2*(T*ε*T) := by
  apply le_of_tendsto (((partialWave_limit (u T)).add (partialWave_limit (b T))).sub
    (partialWave_limit (doubleCos K T (u 0)))).norm
  filter_upwards with n
  rw [← terminal (Finset.range n) T u v,← terminal (Finset.range n) T b c,
    ← paired_start _ T hu hv,add_sub_add_comm,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (H.finite _ ht hg) (J.finite _ ht hd))

end Polygon.Hexagon.Packet.Spectral.Evolution
