import Polygon.OrbitFactorPolynomial

/-! # A simultaneous family of companion operators

The entries of the joint evaluation vector are monomials with exponent
less than the group order in each variable. At a last exponent, use the
orbit characteristic polynomial to return to this finite box.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Filter Topology Finset Module OrbitMetric

variable {V G ι I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] [Group G] [Fintype G] [Fintype I] [DecidableEq I]

abbrev Box (G I : Type) [Fintype G] := I → Fin (Fintype.card G)

abbrev State (G I : Type) [Fintype G] := Box G I → ℝ

def vector (L : I → Dual ℝ V) (x : V) (a : Box G I) := ∏ i, (L i x)^(a i).val

def matrix {K : Type} [Fintype K] :
    (K → ((K → ℝ) →L[ℝ] ℝ)) →L[ℝ] ((K → ℝ) →L[ℝ] (K → ℝ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := ContinuousLinearMap.pi
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def row (c : Finset G → (ι → ℝ) → ℝ) (i : I) (a : Box G I) (y : ι → ℝ) :
    State G I →L[ℝ] ℝ :=
  if h : (a i).val + 1 < Fintype.card G then
    ContinuousLinearMap.proj (Function.update a i ⟨_,h⟩)
  else ∑ s ∈ pieces G, c s y •
    (ContinuousLinearMap.proj (Function.update a i (depth s)) : State G I →L[ℝ] ℝ)

def companion (c : I → Finset G → (ι → ℝ) → ℝ) (y : ι → ℝ) (i : I) :
    State G I →L[ℝ] State G I := matrix (fun a => row (c i) i a y)

variable {c : I → Finset G → (ι → ℝ) → ℝ}

theorem companion_analytic (hc : ∀ i s, AnalyticAt ℝ (c i s) 0) :
    AnalyticAt ℝ (companion c) 0 := by
  apply AnalyticAt.pi (f:=fun i y => companion c y i)
  intro i
  refine (matrix.analyticAt _).comp (f:=fun y a => row (c i) i a y) ?_
  apply AnalyticAt.pi (f:=row (c i) i)
  intro a
  unfold row
  split
  · exact analyticAt_const
  · apply Finset.analyticAt_fun_sum
    intro s _
    exact (hc i s).smul analyticAt_const

omit [Fintype ι] in
set_option maxHeartbeats 600000 in
theorem companion_bound (hz : ∀ i, ∀ s ∈ pieces G, c i s 0 = 0) :
    ‖companion c 0‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  refine (companion c 0 i).opNorm_le_bound zero_le_one (fun v => ?_)
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  change ‖row (c i) i a 0 v‖ ≤ ‖v‖
  unfold row
  split
  · exact norm_le_pi_norm v _
  · rw [sum_eq_zero (fun s hs => by rw [hz i s hs,zero_smul])]
    simp

omit [Group G] in
theorem vector_split (L : I → Dual ℝ V) (x : V) (a : Box G I) (i : I) (j : Fin (Fintype.card G)) :
    vector L x (Function.update a i j) =
      (L i x)^j.val * ∏ k ∈ univ.erase i, (L k x)^(a k).val := by
  unfold vector
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  apply congrArg (_ * ·)
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

omit [Fintype ι] in
theorem companion_eigen (L : I → Dual ℝ V) {y : ι → ℝ} {x : V}
    (he : ∀ i, (L i x)^(Fintype.card G) =
      ∑ s ∈ pieces G, c i s y * (L i x)^(depth s).val) (i : I) :
    companion c y i (vector L x) = L i x • vector L x := by
  ext a
  change row (c i) i a y (vector L x) = L i x * vector L x a
  have ha := vector_split L x a i (a i)
  rw [Function.update_eq_self] at ha
  rw [ha,← mul_assoc,← pow_succ']
  unfold row
  split
  · exact vector_split L x a i _
  · rename_i h
    have he' : (a i).val + 1 = Fintype.card G := by omega
    rw [he',he i,sum_mul]
    simp only [_root_.sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
    exact sum_congr rfl fun s _ => by rw [vector_split,mul_assoc]

end OrbitFactor
end Polygon
