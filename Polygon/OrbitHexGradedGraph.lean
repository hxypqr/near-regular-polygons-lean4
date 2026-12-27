import Polygon.OrbitHexGradedCoefficients
import Polygon.OrbitHexGradedResidues
import Polygon.OrbitHexGradedSparse

/-! Specialization of the Fourier coefficients in the graph ring. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open Concrete
open scoped ComplexConjugate

def Graph (z : ℂ) (r : F) : Prop := (z,r) ∈ Special.clear both
def GraphR (x : ℝ) (r : F) : Prop := Graph x r

namespace Graph
variable {a b : ℂ} {x y : F}

lemma add (h : Graph a x) (k : Graph b y) : Graph (a+b) (x+y) :=
  (Special.clear both).add_mem h k
lemma sub (h : Graph a x) (k : Graph b y) : Graph (a-b) (x-y) :=
  (Special.clear both).sub_mem h k
lemma mul (h : Graph a x) (k : Graph b y) : Graph (a*b) (x*y) :=
  (Special.clear both).mul_mem h k
lemma neg (h : Graph a x) : Graph (-a) (-x) := (Special.clear both).neg_mem h
lemma ofLift (t : Coeff) : Graph (embed t) (reduce t) := t.property
lemma zero : Graph 0 0 := (Special.clear both).zero_mem
lemma one : Graph 1 1 := (Special.clear both).one_mem
lemma nat (n : ℕ) : Graph n n := by
  simpa only [map_natCast] using ofLift (n:Coeff)
lemma int (n : ℤ) : Graph n n := by
  simpa only [map_intCast] using ofLift (n:Coeff)

local instance : Fact (Nat.Prime 10009) := ⟨modulus_prime⟩

lemma half : Graph (2:ℂ)⁻¹ 5005 := by
  have h := ofLift Concrete.half
  rw [map_half,map_half,show (2 : F)⁻¹ = 5005 by decide +kernel] at h
  exact h

lemma product {c : Var → ℂ} {r : Var → F} (h : ∀ j, Graph (c j) (r j)) (l : W) :
    Graph (prodC c l) (productMod r l) := by
  induction l with
  | nil => exact one
  | cons j l ih =>
    simp only [prodC,productMod,List.map_cons,List.prod_cons]
    exact (h j).mul ih

lemma real (h : Graph a x) (k : Graph (conj a) y) : GraphR a.re ((x+y)*5005) := by
  have he : (a.re:ℂ) = (a + conj a) * (2:ℂ)⁻¹ := by
    apply Complex.ext <;> simp; ring
  unfold GraphR
  rw [he]
  exact (h.add k).mul half

end Graph

namespace GraphR
variable {a b : ℝ} {x y : F}

lemma add (h : GraphR a x) (k : GraphR b y) : GraphR (a+b) (x+y) := by
  unfold GraphR; rw [Complex.ofReal_add]; exact Graph.add h k
lemma sub (h : GraphR a x) (k : GraphR b y) : GraphR (a-b) (x-y) := by
  unfold GraphR; rw [Complex.ofReal_sub]; exact Graph.sub h k
lemma mul (h : GraphR a x) (k : GraphR b y) : GraphR (a*b) (x*y) := by
  unfold GraphR; rw [Complex.ofReal_mul]; exact Graph.mul h k
lemma neg (h : GraphR a x) : GraphR (-a) (-x) := by
  unfold GraphR; rw [Complex.ofReal_neg]; exact Graph.neg h
lemma zero : GraphR 0 0 := by unfold GraphR; rw [Complex.ofReal_zero]; exact Graph.zero
lemma one : GraphR 1 1 := by unfold GraphR; rw [Complex.ofReal_one]; exact Graph.one
lemma nat (n : ℕ) : GraphR n n := by unfold GraphR; rw [Complex.ofReal_natCast]; exact Graph.nat _
lemma int (n : ℤ) : GraphR n n := by unfold GraphR; rw [Complex.ofReal_intCast]; exact Graph.int _
lemma two : GraphR 2 2 := by simpa using nat 2
lemma half : GraphR (2:ℝ)⁻¹ 5005 := by
  unfold GraphR; push_cast; exact Graph.half

lemma sum {T : Type} (l : List T) {f : T → ℝ} {g : T → F} (h : ∀ t, GraphR (f t) (g t)) :
    GraphR (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => exact zero
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h j).add ih

end GraphR

lemma freq_ref (j : Var) : freq (σ j) = freq j := (freq_pair j _).mpr (Or.inr rfl)

lemma read_conj (f : V → ℝ) (j : Var) : readCoeff f (σ j) = conj (readCoeff f j) := by
  by_cases h : j = 0
  · subst j
    rw [show σ 0 = 0 by decide]
    simp [readCoeff]
  have hn : σ j ≠ 0 := fun ht => h ((freq_zero j).mp ((freq_ref j).symm.trans ((freq_zero _).mpr ht)))
  have he (u : ℂ) : Graded.axis (σ j) u hn = Graded.axis j u h := by
    apply Subtype.ext
    change raw (freq (σ j)) u = raw (freq j) u
    rw [freq_ref]
  rw [readCoeff,readCoeff,dif_neg hn,dif_neg h,he,he,positive_flip h]
  cases positive j <;> simp [map_ofNat]

lemma numbers_conj (j : Fin 12) (o : Bool) (k : Var) :
    numbers j o (σ k) = conj (numbers j o k) := read_conj _ k

def Residues : Prop := ∀ j o k, Graph (numbers j o k) (residue j o k)

lemma realMod_graph (h : Residues) (j : Fin 12) (o : Bool) (m : W) :
    GraphR (prodC (numbers j o) m).re (realMod (residue j o) m) := by
  refine Graph.real (Graph.product (h j o) m) ?_
  have he : conj (prodC (numbers j o) m) = prodC (numbers j o ∘ σ) m := by
    simp [prodC,map_list_prod,Function.comp_def,numbers_conj]
  rw [he]
  exact Graph.product (fun k => h j o (σ k)) m

end Polygon.Hexagon.Graded

