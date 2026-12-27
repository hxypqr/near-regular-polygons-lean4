import Polygon.OrbitEdgePhysical
import Polygon.OrbitEdgeChain
import Polygon.OrbitEdgePlacement

/-! # Generation from nested wraps of spectral tests

When each placement is counted separately, the common simple residue
can be normalized to one at every wrap. The three remaining links
then need no separate sign or weight data. A placement with the intended
chord orientation must occur, and each such placement must have the
prescribed endpoint variation up to an actual polygon symmetry.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Module Filter Topology Wave OrbitFactor

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]
    {A : Invariants n ι} {a : ℝ → Row ι} {d : ℕ} {u : ℝ} {target : space n → ℝ}

structure Strings (A : Invariants n ι) (a : ℝ → Row ι) (d : ℕ) (u : ℝ)
    (target : space n → ℝ) where
  count : ℕ
  survivors : Finset (Fin count)
  occurs : survivors.Nonempty
  path : ℝ → ℝ → Fin count → Dual ℝ ↥(space n)
  paths : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i x, ContinuousAt (fun s => path t s i x) 0
  ends : ∀ i x, ContinuousAt (fun t => path t 0 i x) 0
  placement : ∀ i ∈ survivors, ∃ P : Placement n, ∀ g, P.Align g →
    ∀ x, path 0 0 i x = target (action n g⁻¹ x)
  wraps : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
    Derivation n A.presentationMap a d (moment (fun i =>
      Pole.link (beta n) (amplitude n) u (u+1+s) *
      Pole.approaching (beta n) (amplitude n) (M n) u
        (if i ∈ survivors then 1/2 else -1/2) t s) (path t s) d)

def Strings.triple (C : Strings A a d u target) (hn : 5 ≤ n) (h₆ : n ≠ 6) :
    Triple A a d u target where
  count := C.count
  survivors := C.survivors
  regular := fun _ _ _ => 1
  path := C.path
  remainder := fun _ _ _ => 0
  relation := by
    filter_upwards [C.wraps] with t ht
    filter_upwards [ht] with s hs
    have h := hs.mem hn h₆
    unfold Wave.moment at h
    simp only [movingWeight,one_mul,add_zero,moment,Finset.mul_sum,mul_assoc] at h ⊢
    exact h
  low _ _ := .const _ _
  bounded := Eventually.of_forall fun _ _ => continuousAt_const
  factors _ := ⟨continuousAt_const,Eventually.of_forall fun _ => continuousAt_const⟩
  paths := C.paths
  ends := C.ends
  sign := by
    obtain ⟨i,hi⟩ := C.occurs
    exact ⟨1,fun _ _ => by norm_num, i,hi,by norm_num⟩
  placement i hi := by
    obtain ⟨P,hP⟩ := C.placement i hi
    obtain ⟨g,hg⟩ := P.aligned hn
    exact ⟨g⁻¹,hP g hg⟩

end Closing
end OrbitMark

namespace OrbitFactor.MarkedSeries
open OrbitMark OrbitMark.Closing

variable {n : ℕ} [NeZero n] {hn : 3 ≤ n} {R : Body} {hR : Regular n R}
    (S : MarkedSeries hn hR)

def StringTests : Prop :=
  ∀ d, 0 < d → d ≤ n → ∃ D : Physical n, ∀ b u, D.toDevelopment.domain.valid b u →
    ∀ choice : Fin d → Mirror.Site n → ℤ,
      Nonempty (Strings (Dihedral.invariants hn) (S.fullRow (Dihedral.invariants hn))
        d u (D.target hn b u choice))

theorem threeLinks_of_strings (h : 5 ≤ n) (h₆ : n ≠ 6) (hs : S.StringTests) : S.ThreeLinks := by
  intro d hd hk
  obtain ⟨D,hD⟩ := hs d hd hk
  refine ⟨D,fun b u hv choice => ?_⟩
  obtain ⟨C⟩ := hD b u hv choice
  exact ⟨C.triple h h₆⟩

theorem generation_from_strings (h : 5 ≤ n) (h₆ : n ≠ 6) (hs : S.StringTests) :
    Generation (S.fullRow (Dihedral.invariants hn)) n :=
  S.generation_from_three h h₆ (S.threeLinks_of_strings h h₆ hs)

end OrbitFactor.MarkedSeries
end Polygon
