import Polygon.OrbitWordParamLocalDefect

/-! # Scheduled estimates from local Cauchy data and Laplace residuals -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}


open Tail Hexagon.Packet.Spectral DirichletMode

namespace LocalStep
variable {K : Body} {A : LocalStep K} {a : Step} {j : ℕ} {ε : ℝ}

/-- The second-order PDE and the velocity defect tested on each input. -/
def LocalWave (A : LocalStep K) (j : ℕ) (a : Step) (ε : ℝ) : Prop :=
  ∃ (V : Branch K a j) (η : ℝ), V.Ends A ∧ 0 ≤ η ∧
    V.LocalBound η ∧ V.mismatch + a.dt * η ≤ ε

theorem LocalWave.equation (H : A.LocalWave j a ε) : A.Equation j a ε := by
  obtain ⟨V,η,h,hη,hb,he⟩ := H
  exact (V.wave h hη hb he).equation

theorem LocalWave.exact (h : A.LocalWave j a 0) (ht : 0 ≤ a.dt) :
    A.recombine a (basis K j) = Hexagon.Packet.Spectral.U K a.dt (basis K j) := by
  have hm := h.equation.cost ht
  rw [modeCost,mul_zero] at hm
  exact (sub_eq_zero.mp (norm_eq_zero.mp (hm.antisymm (norm_nonneg _)))).symm

theorem local_exact (h : ∀ j, A.LocalWave j a 0) (ht : 0 ≤ a.dt) :
    A.recombine a = Hexagon.Packet.Spectral.U K a.dt :=
  ext_basis K fun i => (h i).exact ht

end LocalStep

variable {n k r d : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {C : Cutoff} {x : space n} {B : CircuitFamily n r k}

namespace Schedule
variable {S : Schedule B d} {A : ShortTime hn hR x}

/-- Sufficient local PDE test. The steps may have different spatial
partitions and need not be uniform in time. -/
theorem local_wave_test (H : ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ S.stops h s,
      0 ≤ a.dt ∧ ‖(A h s).recombine a‖ ≤ Real.exp (D * a.dt) ∧
      ∀ j, C.band.weight (h * speed (domain hn hR x h s) j) ≠ 0 →
        (A h s).LocalWave j a (M * h^(target r + 2))) :
    S.AccurateModes (C:=C) A := by
  obtain ⟨M,D,hM,hD,h⟩ := H
  refine equation_test ⟨M,D,hM,hD,?_⟩
  filter_upwards [h] with h hh s hs a ha
  obtain ⟨ht,hnorm,hb⟩ := hh s hs a ha
  exact ⟨ht,hnorm,fun j hj => (hb j hj).equation⟩

/-- Exact local models need no separate bound on the step operators. -/
theorem exact_wave_test (H : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∀ a ∈ S.stops h s, 0 ≤ a.dt ∧ ∀ j, (A h s).LocalWave j a 0) :
    S.AccurateModes (C:=C) A := by
  refine local_wave_test ⟨0,0,le_rfl,le_rfl,?_⟩
  filter_upwards [H] with h hh s hs a ha
  obtain ⟨ht,he⟩ := hh s hs a ha
  rw [LocalStep.local_exact he ht,zero_mul,Real.exp_zero,zero_mul]
  exact ⟨ht,U_bound _ _,fun j _ => he j⟩

end Schedule


end Polygon.Transfer.NormalForm
