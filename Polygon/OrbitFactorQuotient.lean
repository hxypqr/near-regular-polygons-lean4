import Polygon.OrbitFactorJet

/-! # Independence in the quotient by products

Construct the projection from the algebraic independence of the classes
of the centered generators modulo constants and products. Its restriction
to polynomials of degree at most the degree bound covers all rows, as
required by the wave argument.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Finset Module OrbitMetric

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
    {p : ι → V → ℝ}

def discarded (p : ι → V → ℝ) : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ {f | (∃ c : ℝ, f = fun _ => c) ∨
    ∃ m : ℕ, 2 ≤ m ∧ ∃ u : Fin m → ι, f = fun x => ∏ j, coords p x (u j)}

def Independent (p : ι → V → ℝ) : Prop :=
  LinearIndependent ℝ (fun i => (discarded p).mkQ (fun x => coords p x i))

omit [InnerProductSpace ℝ V] in
theorem row_expansion (A : Row ι) [DecidableEq ι] (v : ι → ℝ) :
    A v = ∑ i, A (Pi.single i 1) * v i := by
  have h : ∑ i, v i • (Pi.single i 1 : ι → ℝ) = v := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  apply Eq.trans (congrArg A h.symm)
  rw [map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]

omit [InnerProductSpace ℝ V] in
theorem Independent.projection (h : Independent p) : Nonempty (Projection p) := by
  classical
  let D := discarded p
  let Q : Row ι →ₗ[ℝ] (V → ℝ) := {
    toFun := fun A x => A (coords p x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hk : (D.mkQ.comp Q).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro A hA
    have he : Q A = ∑ i, A (Pi.single i 1) • (fun x => coords p x i) := by
      ext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact row_expansion A _
    rw [LinearMap.comp_apply,he,map_sum] at hA
    simp only [map_smul] at hA
    have hz := Fintype.linearIndependent_iff.mp h (fun i => A (Pi.single i 1)) hA
    ext v
    rw [row_expansion A v]
    exact sum_eq_zero fun i _ => by rw [hz i,zero_mul]
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  have hz (f : V → ℝ) (hf : f ∈ D) : (L.comp D.mkQ) f = 0 := by
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero D).mpr hf,map_zero]
  refine ⟨⟨L.comp D.mkQ,fun c => hz _ (Submodule.subset_span (Or.inl ⟨c,rfl⟩)),
    fun A => ?_,fun m hm u => hz _ (Submodule.subset_span (Or.inr ⟨m,hm,u,rfl⟩))⟩⟩
  exact DFunLike.congr_fun hL A

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem product_degree {k : ℕ} (L : Fin k → Dual ℝ V)
    (s : Finset (Fin k)) :
    Grid.Degree s.card (fun x => ∏ j ∈ s, L j x) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty];exact .const _ _
  | @insert i s h ih =>
    simp only [prod_insert h,card_insert_of_notMem h]
    exact .mul (L i) ih

theorem diagonal_degree {k : ℕ} (M : V [×k]→L[ℝ] ℝ) :
    Grid.Degree k (fun x => M (fun _ => x)) := by
  classical
  let b := Module.finBasis ℝ V
  let term := fun u : Fin k → Fin (finrank ℝ V) =>
    fun x => M (b ∘ u) * ∏ j, b.coord (u j) x
  have he (x) : M (fun _ => x) = ∑ u, term u x := by
    have hx : ∑ i, b.coord i x • b i = x := b.sum_repr x
    calc
      _ = M (fun _ => ∑ i, b.coord i x • b i) := by rw [hx]
      _ = _ := by
        rw [M.map_sum (α:=fun _ => Fin (finrank ℝ V)) (fun _ i => b.coord i x • b i)]
        refine sum_congr rfl (fun u _ => ?_)
        rw [M.map_smul_univ (fun j => b.coord (u j) x) (fun j => b (u j)),smul_eq_mul,mul_comm]
        rfl
  rw [funext he]
  apply Wave.degree_sum univ term
  intro u
  apply Grid.Degree.scale
  simpa only [card_univ,Fintype.card_fin] using product_degree (fun i => b.coord (u i)) univ

theorem Projection.presentation {n : ℕ} (J : Projection p)
    (hp : ∀ i, p i ∈ polys V) (hd : Degrees p n) :
    ∃ B : Wave.Presentation V (Row ι) n, B.project = J.project := by
  refine ⟨⟨J.project,?_⟩,rfl⟩
  intro A
  refine ⟨_,?_,J.linear A⟩
  obtain ⟨P,d,_,hdn,hP⟩ := coords_expansion hp hd
  classical
  rw [show (fun x => A (coords p x)) = fun x =>
    ∑ i, A (Pi.single i 1) * coords p x i from funext (fun _ => row_expansion A _)]
  refine Wave.degree_sum univ (fun i x => A (Pi.single i 1) * coords p x i) ?_
  intro i
  apply Grid.Degree.scale
  let proj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hi := diagonal_degree (proj.compContinuousMultilinearMap (P (d i)))
  have he : (fun x => proj.compContinuousMultilinearMap (P (d i)) (fun _ => x)) =
      (fun x => coords p x i) := by
    ext x
    exact (hP (d i) x i).trans (if_pos rfl)
  rw [he] at hi
  have hg : ∀ j, d i ≤ j → Grid.Degree j (fun x => coords p x i) := by
    intro j hj
    induction hj with
    | refl => exact hi
    | step _ h => exact h.increase
  exact hg n (hdn i)

end OrbitFactor
end Polygon
