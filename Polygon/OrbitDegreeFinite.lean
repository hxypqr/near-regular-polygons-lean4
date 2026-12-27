import Polygon.OrbitDegreeGeneration
import Polygon.OrbitFactorMinimal

/-! # A finite homogeneous invariant list of degree at most n -/

noncomputable section
namespace Polygon
namespace Dihedral
open Module Finset OrbitMetric OrbitFactor

variable {n : ℕ} [NeZero n] {I V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : DihedralGroup n →* (V →ₗ[ℝ] V))
    (b : Basis I ℝ (Dual ℝ V))

abbrev LowIndex (n : ℕ) (I : Type) :=
  Σ d : Fin (n+1), Fin d.val → Option I

def gen (a : LowIndex n I) : V → ℝ :=
  packet ρ a.1.val (∑ j, covector b (a.2 j))

theorem gen_inv (a : LowIndex n I) (g : DihedralGroup n) (x : V) :
    gen ρ b a (ρ g x) = gen ρ b a x := packet_inv ρ _ _ _ _

theorem gen_degrees : Degrees (gen ρ b) n := by
  intro a
  refine ⟨a.1.val,Nat.le_of_lt_succ a.1.isLt,fun t x => ?_⟩
  simp only [gen,packet_apply,map_smul,smul_eq_mul,mul_pow,mul_sum]

variable [FiniteDimensional ℝ V]

theorem gen_low (k : ℕ) (hk : k ≤ n) (L : Dual ℝ V) :
    packet ρ k L ∈ Algebra.adjoin ℝ (Set.range (gen ρ b)) := by
  let S := Algebra.adjoin ℝ (Set.range (gen ρ b))
  by_contra hn
  obtain ⟨Λ,hΛ,hker⟩ := Submodule.exists_le_ker_of_notMem
    (show packet ρ k L ∉ S.toSubmodule from hn)
  let Ξ := Λ.comp (transfer ρ)
  have hz (l : List (Dual ℝ V)) (hl : l.length ≤ k) (hb : ∀ w ∈ l, w ∈ Set.range b) :
      Wave.symbol Ξ k (0+l.sum) = 0 := by
    obtain ⟨f,hf⟩ := slots b k l hl hb
    rw [zero_add,← hf]
    exact hker (show gen ρ b ⟨⟨k,Nat.lt_succ_of_le hk⟩,f⟩ ∈ S.toSubmodule from
      Algebra.subset_adjoin (Set.mem_range_self _))
  have hm : L ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq];exact Submodule.mem_top
  have ht := Grid.simplex (Wave.symbol_degree Ξ k) hz L hm
  rw [zero_add] at ht
  exact hΛ ht

theorem finite_generation (hf : Fixed ρ) : Generates ρ (gen ρ b) :=
  ⟨fun _ => packet_poly _ _ _,fun _ h hi => generated ρ _ hf (gen_low ρ b) h hi⟩

theorem minimal_generation [Fintype I] (hf : Fixed ρ) :
    ∃ s : Finset (LowIndex n I),
      let q := fun i : s => gen ρ b i.val
      Generates ρ q ∧ (∀ i g x, q i (ρ g x) = q i x) ∧
        Degrees q n ∧ Nonempty (Projection q) :=
  reduced_generators (finite_generation ρ b hf) (gen_inv ρ b) (gen_degrees ρ b)

end Dihedral
end Polygon
