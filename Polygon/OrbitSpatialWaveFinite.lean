import Polygon.OrbitSpatialWaveMode

/-! # A Duhamel estimate for arbitrary finite spectral projections -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open Real Set Filter Topology Tail
open scoped InnerProductSpace
variable {K : Body} {T t : ℝ}

structure Forced (K : Body) (T : ℝ) (u v g : ℝ → Mass K) : Prop where
  velocity : ∀ i, ∀ t ∈ Icc (0:ℝ) T, HasDerivAt (fun s => coeff K i (u s)) (coeff K i (v t)) t
  dynamics : ∀ i, ∀ t ∈ Icc (0:ℝ) T, HasDerivAt (fun s => coeff K i (v s))
    (coeff K i (g t) - (speed K i:ℂ)^2 * coeff K i (u t)) t

def probe (s : Finset ℕ) (T : ℝ) (u v : ℝ → Mass K) (t : ℝ) :=
  ∑ i ∈ s, test (speed K i) T (fun b => coeff K i (u b)) (fun b => coeff K i (v b)) t • basis K i

variable {u v g : ℝ → Mass K}

lemma Forced.probe_deriv (H : Forced K T u v g) (s : Finset ℕ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivAt (probe s T u v)
      (∑ i ∈ s, ((fiber (speed K i) (T-t):ℂ) * coeff K i (g t)) • basis K i) t := by
  unfold probe
  apply HasDerivAt.fun_sum
  intro i _
  exact (test_deriv (pos K i) (v:=fun b => coeff K i (v b)) (H.velocity i t ht)
    (H.dynamics i t ht)).smul_const _

theorem Forced.finite (H : Forced K T u v g) (s : Finset ℕ) (hT : 0 ≤ T) {ε : ℝ}
    (he : ∀ t ∈ Icc (0:ℝ) T, ‖g t‖ ≤ ε) :
    ‖probe s T u v T - probe s T u v 0‖ ≤ T*ε*T := by
  have hd := fun t ht => (H.probe_deriv s (t:=t) ht).hasDerivWithinAt (s:=Icc 0 T)
  refine (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C:=T*ε) hd ?_ (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) |>.trans ?_
  · intro t ht
    refine (finite_bound s (fun i => ↑(fiber (speed K i) (T-t))) hT ?_ (g t)).trans
      (mul_le_mul_of_nonneg_left (he t ht) hT)
    intro i
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (fiber_bound (pos K i) (sub_nonneg.mpr ht.2)).trans (sub_le_self T ht.1)
  simp [Real.norm_eq_abs,abs_of_nonneg hT]

end Polygon.Hexagon.Packet.Spectral.Evolution
