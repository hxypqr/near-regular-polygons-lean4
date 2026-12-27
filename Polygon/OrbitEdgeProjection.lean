import Polygon.OrbitDegree

/-! # Reynolds projection for invariant spectral jets

Averaging before projection makes all orbit identifications exact, even
for individual covectors which are not invariant. This modification
leaves the actual partial and full spectral rows unchanged.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Module Finset Filter Topology OrbitMetric OrbitMark

variable {V G ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] [Group G] [Fintype G]

def reynolds (ρ : G →* (V →ₗ[ℝ] V)) :=
  (Fintype.card G : ℝ)⁻¹ • transfer ρ

variable (ρ : G →* (V →ₗ[ℝ] V))

theorem reynolds_fixed {f : V → ℝ} (h : ∀ g x, f (ρ g x) = f x) :
    reynolds ρ f = f := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  rw [reynolds,LinearMap.smul_apply,transfer_const ρ h,inv_smul_smul₀ hn]

theorem reynolds_precomp (f : V → ℝ) (g : G) :
    reynolds ρ (f ∘ ρ g) = reynolds ρ f := by
  have h : transfer ρ (f ∘ ρ g) = transfer ρ f := by
    funext x
    have he : ∑ a, f (ρ (g*a) x) = ∑ a, f (ρ a x) :=
      Equiv.sum_comp (Equiv.mulLeft g) (fun a => f (ρ a x))
    simpa only [transfer_apply,Function.comp_apply,map_mul,Module.End.mul_apply] using he
  rw [reynolds,LinearMap.smul_apply,LinearMap.smul_apply,h]

variable {p : ι → V → ℝ}

def Projection.symmetrize (J : Projection p) (hi : ∀ i g x, p i (ρ g x) = p i x) :
    Projection p where
  project := J.project.comp (reynolds ρ)
  constant c := by
    rw [LinearMap.comp_apply,reynolds_fixed ρ (fun _ _ => rfl),J.constant]
  linear A := by
    have h (g : G) (x : V) : coords p (ρ g x) = coords p x := by
      ext i
      rw [coords,coords,hi]
    rw [LinearMap.comp_apply,reynolds_fixed ρ (fun g x => congrArg A (h g x)),J.linear]
  products k hk u := by
    rw [LinearMap.comp_apply,reynolds_fixed ρ _,J.products k hk]
    intro g x
    simp only [coords,hi]

omit [Fintype G] in
theorem invariant_diag {f : V → ℝ} (P : FormalMultilinearSeries ℝ V ℝ)
    (hf : HasFPowerSeriesAt f P 0) (hi : ∀ g x, f (ρ g x) = f x)
    [FiniteDimensional ℝ V] (g : G) (k : ℕ) (x : V) :
    P k (fun _ => ρ g x) = P k (fun _ => x) := by
  let L := (ρ g).toContinuousLinearMap
  have ha : HasFPowerSeriesAt f P (L 0) := by rw [map_zero];exact hf
  exact diag_unique (ha.compContinuousLinearMap (u:=L) (x:=0)) hf
    (Eventually.of_forall (hi g)) k x

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

namespace Invariants

def symm (A : Invariants n ι) : Invariants n ι :=
  { A with projection := A.projection.symmetrize (action n) A.invariant }

def presentationMap (A : Invariants n ι) : Wave.Presentation ↥(space n) (Row ι) n :=
  A.symm.presentation.choose

theorem presentationMap_project (A : Invariants n ι) :
    A.presentationMap.project = A.projection.project.comp
      (reynolds (V:=↥(space n)) (G:=DihedralGroup n) (action n)) :=
  A.symm.presentation.choose_spec.1

theorem presentationMap_one (A : Invariants n ι) :
    A.presentationMap.project 1 = 0 := A.symm.presentation.choose_spec.2

theorem presentationMap_precomp (A : Invariants n ι) (f : space n → ℝ) (g : DihedralGroup n) :
    A.presentationMap.project (f ∘ action n g) = A.presentationMap.project f := by
  rw [A.presentationMap_project,LinearMap.comp_apply,LinearMap.comp_apply,
    reynolds_precomp (V:=↥(space n)) (G:=DihedralGroup n) _ f g]

theorem presentationMap_power (A : Invariants n ι) (d : ℕ) (ξ : Dual ℝ ↥(space n))
    (g : DihedralGroup n) :
    A.presentationMap.project (Wave.power d (ξ.comp (action n g))) =
      A.presentationMap.project (Wave.power d ξ) :=
  A.presentationMap_precomp (Wave.power d ξ) g

end Invariants

namespace MarkedSeries
variable (S : MarkedSeries hn hR) (A : Invariants n ι)

theorem partial_diagonal (H : ℕ) {t : ℝ} (ht : 0 < t) (k : ℕ)
    (g : DihedralGroup n) (x : space n) :
    S.partialSeries H t k (fun _ => action n g x) = S.partialSeries H t k (fun _ => x) :=
  invariant_diag (V:=↥(space n)) (G:=DihedralGroup n) (action n) _
    (S.expansion H t ht) (trace_inv H t) g k x

theorem full_diagonal {t : ℝ} (ht : 0 < t) (k : ℕ) (hk : k ≤ n)
    (g : DihedralGroup n) (x : space n) :
    S.fullSeries t k (fun _ => action n g x) = S.fullSeries t k (fun _ => x) :=
  tendsto_nhds_unique ((S.convergence t ht k hk (action n g x)).congr'
    (Eventually.of_forall fun H => S.partial_diagonal H ht k g x)) (S.convergence t ht k hk x)

theorem project_full {t : ℝ} (ht : 0 < t) :
    A.presentationMap.project (jet n (S.fullSeries t)) = S.fullRow A t := by
  rw [A.presentationMap_project,LinearMap.comp_apply,
    reynolds_fixed (V:=↥(space n)) (G:=DihedralGroup n) _ _]
  · rfl
  · intro g x
    exact sum_congr rfl fun k hk => S.full_diagonal ht k (Nat.le_of_lt_succ (mem_range.mp hk)) g x

theorem project_partial (H : ℕ) {t : ℝ} (ht : 0 < t) :
    A.presentationMap.project (jet n (S.partialSeries H t)) = S.partialRow A H t := by
  rw [A.presentationMap_project,LinearMap.comp_apply,
    reynolds_fixed (V:=↥(space n)) (G:=DihedralGroup n) _ _]
  · rfl
  · intro g x
    exact sum_congr rfl fun k _ => S.partial_diagonal H ht k g x

end MarkedSeries
end OrbitFactor
end Polygon
