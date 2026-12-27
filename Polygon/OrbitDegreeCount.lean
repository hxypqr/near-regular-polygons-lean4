import Polygon.OrbitDegree
import Polygon.OrbitMarkDimension

/-! # Bounding the number of minimal dihedral invariants

A polynomial of degree at most n is determined by its simplex grid.
The grid consists of the sums of n basis vectors with zero allowed,
hence is indexed by symmetric powers. The constant function supplies
one extra dimension beyond the invariant classes.
-/

noncomputable section
namespace Polygon
namespace Dihedral
open Module Finset OrbitFactor

variable {I V ι : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ}

def simplexPoint (b : I → V) (s : Sym (Option I) n) :=
  (s.toMultiset.map (fun i => i.elim 0 b)).sum

omit [Module ℝ V] in
theorem simplexPoint_exists (b : I → V) (l : List V)
    (h : ∀ v ∈ l, v ∈ Set.range b) (hl : l.length ≤ n) :
    ∃ s : Sym (Option I) n, simplexPoint b s = l.sum := by
  have H : ∃ m : Multiset (Option I),
      m.card = l.length ∧ (m.map (fun i => i.elim 0 b)).sum = l.sum := by
    clear hl
    induction l with
    | nil => exact ⟨0,by simp,by simp⟩
    | cons x l ih =>
      obtain ⟨i,rfl⟩ := h x (List.mem_cons_self ..)
      obtain ⟨m,hm,he⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      exact ⟨some i ::ₘ m,by simp [hm],by simp [he]⟩
  obtain ⟨m,hm,he⟩ := H
  let z : Multiset (Option I) := Multiset.replicate (n-l.length) none
  have hz : (z+m).card = n := by simp [z,hm,Nat.sub_add_cancel hl]
  refine ⟨Sym.mk (z+m) hz,?_⟩
  change ((z+m).map (fun i => i.elim 0 b)).sum = l.sum
  simp [z,he]

theorem simplexPoint_ext (b : Basis I ℝ V) {f : V → ℝ}
    (hd : Grid.Degree n f) (h : ∀ s : Sym (Option I) n, f (simplexPoint b s) = 0) :
    f = 0 := by
  have hh (l : List V) (hl : l.length ≤ n) (hb : ∀ v ∈ l, v ∈ Set.range b) :
      f (0 + l.sum) = 0 := by
    obtain ⟨s,hs⟩ := simplexPoint_exists b l hb hl
    rw [zero_add,← hs,h]
  ext x
  have hx : x ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq];exact Submodule.mem_top
  simpa only [zero_add,Pi.zero_apply] using Grid.simplex hd hh x hx

variable [Fintype ι] [FiniteDimensional ℝ V]

def affine (f : ι → V → ℝ) : (ℝ × (ι → ℝ)) →ₗ[ℝ] (V → ℝ) where
  toFun c := (fun _ => c.1) + ∑ i, c.2 i • f i
  map_add' u v := by
    ext x
    simp only [Pi.add_apply,Finset.sum_apply,Prod.fst_add,Prod.snd_add,Pi.smul_apply,
      smul_eq_mul,add_mul,sum_add_distrib]
    ring
  map_smul' t u := by
    ext x
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    change t * u.1 + (∑ i, t * u.2 i * f i x) = t * (u.1 + ∑ i, u.2 i * f i x)
    simp only [mul_sum,mul_add,mul_assoc]

omit [FiniteDimensional ℝ V] in
theorem affine_degree (f : ι → V → ℝ) (hf : ∀ i, Grid.Degree n (f i))
    (c : ℝ × (ι → ℝ)) : Grid.Degree n (affine f c) := by
  change Grid.Degree n ((fun _ => c.1) + ∑ i, c.2 i • f i)
  simp only [Pi.add_def,Finset.sum_fn,Pi.smul_def,smul_eq_mul]
  exact .add (.const _ _) (Wave.degree_sum univ (fun i x => c.2 i * f i x)
    fun i => .scale _ (hf i))

theorem presentation_bound (B : Wave.Presentation V (Row ι) n)
    (h : ∀ c, B.project (fun _ => c) = 0) :
    Fintype.card ι ≤ (finrank ℝ V + n).choose n - 1 := by
  classical
  let b := Module.finBasis ℝ V
  let T := Sym (Option (Fin (finrank ℝ V))) n
  let U : (V → ℝ) →ₗ[ℝ] (T → ℝ) := LinearMap.funLeft ℝ ℝ (simplexPoint b)
  choose f hf hB using fun i : ι => B.cover (ContinuousLinearMap.proj i)
  have hi : Function.Injective (U.comp (affine f)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    have he := simplexPoint_ext b (affine_degree f hf c) (fun s => congrFun hc s)
    change ((fun _ => c.1) + ∑ i, c.2 i • f i) = 0 at he
    have hz := congrArg B.project he
    rw [map_add,h,zero_add,map_sum,map_zero] at hz
    simp only [map_smul,hB] at hz
    have hz' : c.2 = 0 := by
      ext i
      have ht := DFunLike.congr_fun hz (Pi.single i 1 : ι → ℝ)
      simpa [_root_.sum_apply,Pi.single_apply] using ht
    rw [hz'] at he
    have he' := congrFun he (0 : V)
    exact Prod.ext (by simpa using he') hz'
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Module.finrank_pi] at hr
  unfold T at hr
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin,
    show finrank ℝ V + 1 + n - 1 = finrank ℝ V + n by omega] at hr
  omega

theorem count {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Invariants n ι) :
    Fintype.card ι ≤ (3*n-3).choose n - 1 := by
  obtain ⟨B,hB⟩ := A.projection.presentation A.generates.1 A.degrees
  have h := presentation_bound B (by rw [hB];exact A.projection.constant)
  rw [OrbitMark.dimension hn,show 2*n-3+n = 3*n-3 by omega] at h
  exact h

theorem selected_card {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (selected hn).card ≤ (3*n-3).choose n - 1 := by
  simpa only [Fintype.card_coe] using count hn (invariants hn)

end Dihedral
end Polygon
