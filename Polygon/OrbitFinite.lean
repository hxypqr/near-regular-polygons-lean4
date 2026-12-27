import Polygon.OrbitReynolds

/-! # Explicit finite polynomial generators

The index of a generator is a degree k up to the group order, followed
by k slots populated by basis covectors or zero. The corresponding
generator is the orbit sum of the kth power of the sum of the slots.
This construction does not depend on selecting representatives of
indecomposable invariants.
-/

noncomputable section
namespace Polygon
namespace OrbitMetric
open Module Finset

variable {G I V : Type} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V →ₗ[ℝ] V)) (b : Basis I ℝ (Dual ℝ V))

abbrev Index (G I : Type) [Fintype G] :=
  Σ d : Fin (Fintype.card G + 1), Fin d.val → Option I

def covector : Option I → Dual ℝ V
  | none => 0
  | some i => b i

def generator (a : Index G I) : V → ℝ :=
  packet ρ a.1.val (∑ i, covector b (a.2 i))

theorem generator_inv (a : Index G I) (g : G) (x : V) :
    generator ρ b a (ρ g x) = generator ρ b a x := packet_inv ρ _ _ _ _

theorem generator_scale (a : Index G I) (t : ℝ) (x : V) :
    generator ρ b a (t • x) = t^a.1.val * generator ρ b a x := by
  simp only [generator,packet_apply,map_smul,smul_eq_mul,mul_pow,mul_sum]

theorem packet_poly (d : ℕ) (L : Dual ℝ V) : packet ρ d L ∈ polys V := by
  have h : (∑ g : G, (⇑(L.comp (ρ g)) : V → ℝ)^d) ∈ polys V :=
    (polys V).sum_mem fun g _ => (polys V).pow_mem
      (Algebra.subset_adjoin (Set.mem_range_self (L.comp (ρ g)))) d
  convert h using 1
  funext x
  simp only [packet_apply,Finset.sum_apply,Pi.pow_apply,LinearMap.comp_apply]

theorem generator_poly (a : Index G I) : generator ρ b a ∈ polys V :=
  packet_poly ρ _ _

theorem slots (d : ℕ) (l : List (Dual ℝ V)) (hd : l.length ≤ d)
    (hl : ∀ w ∈ l, w ∈ Set.range b) :
    ∃ f : Fin d → Option I, (∑ i, covector b (f i)) = l.sum := by
  induction d generalizing l with
  | zero =>
    have he : l = [] := by simpa using hd
    subst l
    exact ⟨fun _ => none,by simp⟩
  | succ d ih =>
    cases l with
    | nil => exact ⟨fun _ => none,by simp [covector]⟩
    | cons u l =>
      obtain ⟨i,rfl⟩ := hl u (by simp)
      obtain ⟨f,hf⟩ := ih l (by simpa using hd) (fun w hw => hl w (by simp [hw]))
      refine ⟨Fin.cons (some i) f,?_⟩
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hf,List.sum_cons]
      rfl

variable [Fintype I] [FiniteDimensional ℝ V]

/-- It suffices to express each member of the finite explicit list in
the algebra of the proposed generators. -/
theorem generates_of_packets {ι : Type} {p : ι → V → ℝ}
    (hp : ∀ i, p i ∈ polys V)
    (h : ∀ a : Index G I, generator ρ b a ∈ Algebra.adjoin ℝ (Set.range p)) :
    Generates ρ p := by
  apply generates_of_basis b hp
  intro k hk l hl hs
  obtain ⟨f,hf⟩ := slots b k l hl hs
  rw [← hf]
  exact h ⟨⟨k,Nat.lt_succ_of_le hk⟩,f⟩

theorem finite_generators : Generates ρ (generator ρ b) :=
  generates_of_packets ρ b (generator_poly ρ b)
    (fun a => Algebra.subset_adjoin (Set.mem_range_self a))

end OrbitMetric
end Polygon
