import Polygon.CapacityLimitingBasis
import Polygon.CapacityMassPointwise

/-! # Continuous representatives along a common subsequence -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory CornerRate.Kernel
open scoped Topology NNReal
attribute [local instance] separable
variable {A R : Body} {P K : ℕ → Body} {M : LimitModes R}

structure Converging (F : Family A R P K) (M : LimitModes R) where
  u : ℕ → ℕ → Plane → ℝ
  L : ℕ → ℝ≥0
  ae : ∀ k j, ⇑(F.weakMode k j).1 =ᵐ[volume] u k j
  lip : ∀ k j, LipschitzWith (L j) (u k j)
  pos : ∀ k p, p ∈ interior (F.outer k).pts → 0 < u k 0 p
  tends : ∀ j x, Tendsto (fun k => u k j x) atTop (𝓝 (M.rep j x))

theorem Setting.converging (T : Setting A R P K) (h : Approaches P R)
    (hm : T.family.HasLimit M) : Nonempty (Converging T.family M) := by
  choose L hL using T.family.uniform_modes h
  choose u hl he using hL
  refine ⟨⟨fun k j => u j k,L,fun k j => he j k,fun k j => hl j k,?_,?_⟩⟩
  · intro k
    exact T.scalar_positive (i := k) ((he 0 k).mono fun _ hx _ => hx)
      (hl 0 k).continuous.continuousOn
  · intro j
    exact lip_mass_limit (hm j) (hl j) (M.rep_continuous j) (he j) (M.rep_ae j)

lemma LimitModes.rep_ground (M : LimitModes R) (x : Plane) :
    M.rep 0 x = M.c 0 0 * pointMode R 0 x := by
  rw [rep,modeBlock_zero,Finset.sum_singleton]

theorem Converging.ground_pos {F : Family A R P K} (C : Converging F M)
    (p : Plane) (hp : p ∈ interior R.pts) : 0 < M.c 0 0 * pointMode R 0 p := by
  have h : 0 ≤ M.rep 0 p := by
    apply ge_of_tendsto (C.tends 0 p)
    filter_upwards [F.near_outer.at_point hp] with i hi
    exact (C.pos i p hi).le
  rw [M.rep_ground] at h
  exact lt_of_le_of_ne h (mul_ne_zero (by
    intro he
    have := M.sign
    simp [he] at this) (ground_ne hp)).symm

end Polygon.Capacity.Dirichlet
