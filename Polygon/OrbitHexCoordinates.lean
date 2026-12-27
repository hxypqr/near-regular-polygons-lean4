import Polygon.OrbitHexEntryData

/-! # Computing the entries from dual evaluations

In real homogeneous coordinates the only matrix check is the
specialization of one explicit scalar per entry. Both reconstruction
identities follow from biorthogonality and the grading. -/
noncomputable section
namespace Polygon
namespace Hexagon.Concrete
open Real Module OrbitMark OrbitFactor Transfer Finset

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {A : Invariants n ι}

def axes (u : ∀ i, Fin (width i) → Row ι) (i : Fin 6) :=
  Submodule.span ℝ (Set.range (u i))

structure Coordinates (A : Invariants n ι) where
  d : ι → ℕ
  graded : Grading A d
  u : ∀ i, Fin (width i) → Row ι
  dual : ∀ i, Fin (width i) → ι → ℝ
  covers : ∀ i j, d j = i.val+1 → ContinuousLinearMap.proj j ∈ axes u i
  pairing : ∀ i j k, u i j (dual i k) = if j = k then 1 else 0

namespace Coordinates
variable (F : Coordinates A)

lemma reconstruct (i : Fin 6) (w : Row ι) (hw : w ∈ axes F.u i) :
    ∑ k, w (F.dual i k) • F.u i k = w := by
  induction hw using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨j,rfl⟩ := hm
    simp [F.pairing,ite_smul]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [_root_.add_apply,add_smul,sum_add_distrib,hx,hy]
  | smul a x _ hx =>
    simp only [_root_.smul_apply,smul_eq_mul,mul_smul,← smul_sum,hx]

lemma projected (i : Fin 6) (P : Pair n) (b : ℕ) :
    P.normalizedRow A b (i.val+1) ∈ axes F.u i := by
  have hp := graded_support A F.d F.graded (Nat.succ_pos i.val) _ (F.covers i)
  exact (axes F.u i).add_mem ((axes F.u i).smul_mem _ (hp _)) ((axes F.u i).smul_mem _ (hp _))

def entries (pairs : Fin 12 → Pair n) (i : Fin 6) (j k : Fin (width i)) : ℝ :=
  (pairs (sample i j)).normalizedRow A (trials (sample i j)) (i.val+1) (F.dual i k)

theorem data (pairs : Fin 12 → Pair n) (cut : ∀ i : Fin 6, Fin (width i) → Cutoff)
    (hb : ∀ i j, (pairs (sample i j)).family.Bounds hn hR (cut i j) (i.val+1))
    (hh : ∀ i, (pairs i).Honeycomb (trials i))
    (he : ∀ i j k, Compatible i j k (F.entries pairs i j k)) :
    EntryData hn hR A := by
  let M (i : Fin 6) : Matrix (Fin (width i)) (Fin (width i)) ℂ :=
    Matrix.of fun j k => F.entries pairs i j k
  refine ⟨M,F.d,F.u,(fun _ _ => 0),pairs,cut,he,F.graded,?_,hb,hh,?_,?_⟩
  · intro i j hj
    exact Submodule.span_mono Set.subset_union_left (F.covers i j hj)
  · intro i j
    simp only [M,Matrix.of_apply,Complex.ofReal_re,smul_zero,sub_zero]
    exact F.reconstruct i _ (F.projected i _ _)
  · intro i j
    simp [M]

end Coordinates
end Hexagon.Concrete
end Polygon
