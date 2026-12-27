import Polygon.OrbitWordParamModePartition
import Polygon.CapacityWeakExpansion

/-! # Projecting the cut commutators onto genuine pairwise spatial overlaps -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Spectral CornerRate.Kernel Capacity.Dirichlet
open scoped InnerProductSpace ContDiff

namespace DirichletMode

variable {K : Body} {a : Step}

lemma project_sum {ι : Type} [Fintype ι] (f : ι → Strict.Scalar) :
    project K (∑ i, f i) = ∑ i, project K (f i) := by
  apply ext_modes
  intro k
  simp only [inner_sum,projection,Complex.ofReal_sum]

lemma orthogonal_zero {g : Strict.Scalar} (hp : project K g = 0) {z : Strict.Pair}
    (hz : z ∈ Strict.H0 K) : ⟪z.1,g⟫_ℝ = 0 := by
  obtain ⟨v,rfl⟩ := Tail.Physical.recover hz
  have h (i : ℕ) : ⟪Tail.Physical.e K i,g⟫_ℝ = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,← modePair_scalar,← projection,hp,inner_zero_right]
  have ht := (Tail.Physical.expand_mass v).tendsto_sum_nat
  have hl := ht.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=g))
  refine tendsto_nhds_unique hl ?_
  simp only [sum_inner,real_inner_smul_left,h,mul_zero,Finset.sum_const_zero]
  exact tendsto_const_nhds

namespace Partition
variable (P : Partition K a) (j : ℕ)

lemma one_ae :
    ∀ᵐ x ∂volume, x ∈ interior K.pts → ∑ i, P.χ i x = 1 := by
  filter_upwards [a.cuts.total,ae_all_iff.mpr P.agrees] with x ht ha hx
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,←ht]
  exact Finset.sum_congr rfl fun i _ => (ha i hx).symm

theorem split_project (g : Strict.Scalar) :
    (∑ i, project K ((P.cut i).mul.scalar g)) = project K g := by
  rw [←project_sum]
  apply ext_modes
  intro k
  rw [projection,projection]
  congr 1
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i => (P.cut i).mul.scalar g),
    ae_all_iff.mpr (fun i => (P.cut i).mul.scalar_eq g),modePair_ae K k,P.one_ae]
    with x hs hm he ht
  by_cases hx : x ∈ interior K.pts
  · simp only [hs,hm,←sum_mul,ht hx,one_mul]
  rw [he,pointMode_outside K k hx,inner_zero_left,inner_zero_left]

lemma push_zero (i : Fin a.count) {g : Strict.Scalar} (h : project K g = 0) :
    project K ((P.cut i).mul.scalar g) = 0 := by
  apply ext_modes
  intro k
  rw [inner_zero_right,projection,←(P.cut i).sym_scalar]
  have he := orthogonal_zero h ((P.cut i).mul.preserves (P.cut i).smooth (modePair_H0 K k))
  rw [(P.cut i).mul.act_eq] at he
  rw [show ⟪(P.cut i).mul.scalar (modePair K k).1,g⟫_ℝ = 0 from he,Complex.ofReal_zero]

/-- The i-th gradient error multiplied by the k-th spatial cutoff, then
compressed to the mass space. -/
def fragment (i k : Fin a.count) : Mass K :=
  project K ((P.cut k).mul.scalar ((P.cut i).source (modePair K j)))

theorem row (i : Fin a.count) :
    ∑ k, P.fragment j i k = P.source j i := P.split_project _

theorem column (k : Fin a.count) :
    ∑ i, P.fragment j i k = 0 := by
  unfold fragment
  rw [←project_sum,←map_sum]
  apply P.push_zero
  rw [project_sum]
  exact P.cancel j

/-- The source cancellation is pairwise. One only needs to compare the
two local wave propagators acting on data supported in their overlap. -/
theorem compare (T : Fin a.count → Tail.Operators (Mass K)) :
    ∑ i, T i (P.source j i) = ∑ i, ∑ k, (T i - T k) (P.fragment j i k) := by
  simp only [_root_.sub_apply,Finset.sum_sub_distrib,←map_sum,P.row]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← map_sum,P.column,map_zero,Finset.sum_const_zero,sub_zero]

end Partition

end DirichletMode

end Polygon.Transfer.NormalForm
