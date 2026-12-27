import Polygon.OrbitFactorJet

/-! # One finite list of marked directions for all heat rows

Every linear projection of the marked Taylor polynomial is an explicit
linear combination of evaluations on lines, with the same directions
and weights for every input function. Pointwise convergence of those
coefficients suffices for convergence of the projected derivative.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Filter Topology Module Finset

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def diagonal (k : ℕ) :
    MultilinearMap ℝ (fun _ : Fin k => V) ℝ →ₗ[ℝ] (V → ℝ) where
  toFun m := fun x => m (fun _ => x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluate (S : Submodule ℝ (V → ℝ)) (v : V) : Dual ℝ S where
  toFun x := x.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem evaluate_span (S : Submodule ℝ (V → ℝ)) [FiniteDimensional ℝ S] :
    Submodule.span ℝ (Set.range (evaluate S)) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply bot_unique
  intro φ hφ
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℝ S).surjective φ
  have he : x = 0 := by
    apply Subtype.ext
    ext v
    exact (Submodule.mem_dualAnnihilator _).mp hφ (evaluate S v)
      (Submodule.subset_span (Set.mem_range_self v))
  rw [he,map_zero]
  exact Submodule.zero_mem _

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem reconstruction (S : Submodule ℝ (V → ℝ)) [FiniteDimensional ℝ S] :
    ∃ (m : ℕ) (v : Fin m → V) (w : Fin m → S), ∀ x : S,
      (∑ i, x.val (v i) • w i) = x := by
  classical
  obtain ⟨I,a,_,ha,hi⟩ := exists_linearIndependent' ℝ (evaluate S)
  rw [evaluate_span] at ha
  let b := Basis.mk hi ha.ge
  let e := Module.evalEquiv ℝ S
  letI : Fintype I := Fintype.ofEquiv _ (b.indexEquiv (Module.finBasis ℝ _)).symm
  let j := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,a ∘ j,fun i => e.symm (b.coord (j i)),fun x => ?_⟩
  have h := congrArg e.symm (b.sum_dual_apply_smul_coord (e x))
  rw [e.symm_apply_apply,map_sum] at h
  simp only [map_smul] at h
  apply Eq.trans _ h
  refine Fintype.sum_equiv j _ _ (fun i => ?_)
  rw [show b (j i) = evaluate S (a (j i)) from Basis.mk_apply hi ha.ge _]
  rfl

def truncated (n : ℕ) :
    ((k : Fin (n+1)) → MultilinearMap ℝ (fun _ : Fin k.val => V) ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun m := ∑ k, diagonal k.val (m k)
  map_add' f g := by simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply,map_smul,smul_sum,RingHom.id_apply]

omit [FiniteDimensional ℝ V] in
theorem jet_mem (n : ℕ) (P : FormalMultilinearSeries ℝ V ℝ) :
    jet n P ∈ LinearMap.range (truncated n) := by
  refine ⟨fun k => (P k.val).toMultilinearMap,?_⟩
  ext x
  simp only [truncated,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply]
  exact Fin.sum_univ_eq_sum_range (fun k => P k (fun _ => x)) (n+1)

variable {ι : Type} [Fintype ι] {p : ι → V → ℝ}

structure Directions (V ι : Type) [Fintype ι] (n : ℕ) where
  count : ℕ
  dir : Fin count → V
  order : Fin count → ℕ
  weight : Fin count → Row ι
  bound : ∀ i, order i ≤ n

def Directions.row {n : ℕ} (d : Directions V ι n)
    (P : FormalMultilinearSeries ℝ V ℝ) : Row ι :=
  ∑ i, P (d.order i) (fun _ => d.dir i) • d.weight i

theorem Projection.directions (J : Projection p) (n : ℕ) :
    ∃ D : Directions V ι n, ∀ P, J.project (jet n P) = D.row P := by
  classical
  let S := LinearMap.range (truncated (V:=V) n)
  obtain ⟨m,v,w,he⟩ := reconstruction S
  let j := (Fintype.equivFin (Fin m × Fin (n+1))).symm
  let D : Directions V ι n :=
    ⟨_,fun i => v (j i).1,fun i => (j i).2.val,fun i => J.project (w (j i).1).val,
      fun i => Nat.le_of_lt_succ (j i).2.isLt⟩
  refine ⟨D,fun P => ?_⟩
  have h := congrArg (J.project.comp S.subtype) (he ⟨jet n P,jet_mem n P⟩)
  rw [map_sum] at h
  simp only [map_smul,LinearMap.comp_apply,Submodule.subtype_apply] at h
  rw [← h]
  let F := fun z : Fin m × Fin (n+1) =>
    P z.2.val (fun _ => v z.1) • J.project (w z.1).val
  have hu : D.row P = ∑ z, F z := Fintype.sum_equiv j _ _ fun _ => rfl
  rw [hu,Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  rw [jet,← Fin.sum_univ_eq_sum_range,sum_smul]

omit [FiniteDimensional ℝ V] in
theorem Directions.limit {n : ℕ} (d : Directions V ι n)
    {P : ℕ → FormalMultilinearSeries ℝ V ℝ} {Q : FormalMultilinearSeries ℝ V ℝ}
    (h : ∀ i, Tendsto (fun H => P H (d.order i) (fun _ => d.dir i)) atTop
      (𝓝 (Q (d.order i) (fun _ => d.dir i)))) :
    Tendsto (fun H => d.row (P H)) atTop (𝓝 (d.row Q)) := by
  unfold row
  exact tendsto_finsetSum _ fun i _ => (h i).smul_const _

theorem Projection.limit (J : Projection p) {n : ℕ}
    {P : ℕ → FormalMultilinearSeries ℝ V ℝ} {Q : FormalMultilinearSeries ℝ V ℝ}
    (h : ∀ k ≤ n, ∀ x, Tendsto (fun H => P H k (fun _ => x)) atTop
      (𝓝 (Q k (fun _ => x)))) :
    Tendsto (fun H => J.project (jet n (P H))) atTop (𝓝 (J.project (jet n Q))) := by
  obtain ⟨d,hd⟩ := J.directions n
  simp only [hd]
  exact d.limit fun i => h _ (d.bound i) _

end OrbitFactor
end Polygon
