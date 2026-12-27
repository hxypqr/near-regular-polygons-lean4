import Polygon.Packing
import Polygon.Scaling
import Polygon.DomainPacking
import Polygon.Index
import Polygon.Inradius
import Polygon.SpectralGrowth
import Polygon.Strip
import Polygon.Compact

/-! Compactness from ordered finite spectral measurements. A long body
containing a fixed disk contains arbitrarily many disjoint smaller disks.
An index beyond the common Rayleigh bound then rules out escape. -/
noncomputable section
open Metric Real Set Filter Topology
namespace Polygon.Selection

def DiskBound : Prop :=
  ∀ {r : ℝ}, 0 < r → ∃ b : ℝ, ∀ (K : Body) (j : ℕ) (x : ℕ → Plane),
    (∀ i ≤ j, ball (x i) r ⊆ K.pts) →
    (∀ i k : ℕ, i < k → k ≤ j → Disjoint (ball (x i) r) (ball (x k) r)) → eigen K j ≤ b

theorem long_domain (D : DiskBound) {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, ∀ (K : Body) (j : ℕ), (∃ c, ball c r ⊆ K.pts) → b < eigen K j →
      diam K.pts ≤ 2*(2*((j+1:ℕ):ℝ)*r) := by
  obtain ⟨b,hb⟩ := D (half_pos hr)
  refine ⟨b,?_⟩
  rintro K j ⟨c,hc⟩ hbig
  let N := j+1
  have hN : 0 < (2:ℝ)*N := by unfold N; positivity
  have hnear (x) (hx : x ∈ K.pts) : dist x c < 2 * (N:ℝ) * r := by
    by_contra! hfar
    let t (i : ℕ) := (i:ℝ)/(2*N)
    let center (i : ℕ) := c + t i • (x-c)
    apply hbig.not_ge
    apply hb K j center
    · intro i hi
      refine small_disks hx hc (by unfold t; positivity) ?_
      have hi' : (i:ℝ) < N := by exact_mod_cast (show i < N by omega)
      exact (div_le_iff₀ hN).mpr (by linarith)
    intro i k hik _
    apply ball_disjoint_ball
    have hi : (i:ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hik
    have hs : 1/(2*(N:ℝ)) ≤ t k - t i := by
      unfold t
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    have ht : t i ≤ t k := sub_nonneg.mp ((by positivity : 0 ≤ 1/(2*(N:ℝ))).trans hs)
    unfold center
    rw [dist_add_left, dist_comm, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ht), ← dist_eq_norm, add_halves]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs dist_nonneg)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hN,mul_comm]
    exact hfar
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  linarith [hnear x hx,hnear y hy,dist_triangle x c y,dist_comm c y]

theorem by_packing (D : DiskBound) {R : Body} (hz : Tendsto (eigen R) atTop atTop) :
    CompactInputs R := by
  have h := inradius strip
  refine ⟨fun hp => spectral_continuity scaled_inclusion hp,?_⟩
  intro K hlim
  obtain ⟨r,hr,hi⟩ := h (eigen R 0+1)
  obtain ⟨b,hb⟩ := long_domain D hr
  obtain ⟨j,hj⟩ := (hz.eventually_gt_atTop b).exists
  apply select h K (eigen R 0+1) (2*(2*((j+1:ℕ):ℝ)*r))
  filter_upwards [(hlim 0).eventually (gt_mem_nhds (lt_add_one _)),
    (hlim j).eventually (lt_mem_nhds hj)] with i he hf
  exact ⟨he.le, hb _ j (hi _ he.le) hf⟩

theorem finite_compactness (R : Body) : CompactInputs R :=
  by_packing (fun hr => Trials.disk_bound hr) (eigen_diverges R)

end Polygon.Selection
