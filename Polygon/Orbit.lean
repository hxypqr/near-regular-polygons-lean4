import Polygon.Moments

/-! Exact orbit separation from polynomial invariant generation.
This argument has no quantitative Łojasiewicz input. -/
noncomputable section
open Set
namespace Polygon.Orbit

variable {V G : Type} [AddCommGroup V] [Module ℝ V] [Group G] [Fintype G]

def polys (V : Type) [AddCommGroup V] [Module ℝ V] : Subalgebra ℝ (V → ℝ) :=
  Algebra.adjoin ℝ (Set.range fun L : V →ₗ[ℝ] ℝ => (⇑L : V → ℝ))

variable (ρ : G →* (V →ₗ[ℝ] V))

/-- A point x is separated from the entire orbit of y by the product
of sums of squares, one for each marked copy of y. -/
theorem polynomial {x y : V} (hne : ∀ g, ρ g y ≠ x) :
    ∃ F ∈ polys V, (∀ g z, F (ρ g z) = F z) ∧ F x = 0 ∧ F y ≠ 0 := by
  classical
  have hpoint (g : G) : ∃ L : V →ₗ[ℝ] ℝ, L (ρ g y) - L x ≠ 0 := by
    have h : ρ g y - x ∉ (⊥ : Submodule ℝ V) := by
      simpa [Submodule.mem_bot, sub_eq_zero] using hne g
    obtain ⟨L, hv, _⟩ := Submodule.exists_le_ker_of_notMem h
    exact ⟨L, by simpa using hv⟩
  choose L hL using hpoint
  let f : V → ℝ := fun z => ∑ g : G, (L g z - L g x)^2
  let F : V → ℝ := fun z => ∏ a : G, f (ρ a z)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have hm (a g : G) : (fun z => L g (ρ a z) - L g x) ∈ polys V := by
      exact (polys V).sub_mem
        (Algebra.subset_adjoin (Set.mem_range_self ((L g).comp (ρ a))))
        ((polys V).algebraMap_mem (L g x))
    have h (a : G) : (fun z => f (ρ a z)) ∈ polys V := by
      have h' : (∑ g : G, (fun z => L g (ρ a z) - L g x)^2) ∈ polys V :=
        (polys V).sum_mem (fun g _ => (polys V).pow_mem (hm a g) 2)
      convert h' using 1
      funext z
      simp [f, Finset.sum_apply]
    have h' : (∏ a : G, (fun z => f (ρ a z))) ∈ polys V := (polys V).prod_mem (fun a _ => h a)
    convert h' using 1
    funext z
    simp [F, Finset.prod_apply]
  · intro g z
    have hh : (∏ i : G, f (ρ (i*g) z)) = ∏ i : G, f (ρ i z) :=
      Equiv.prod_comp (Equiv.mulRight g) (fun a => f (ρ a z))
    simpa only [F, map_mul, Module.End.mul_apply] using hh
  · apply Finset.prod_eq_zero (Finset.mem_univ (1 : G))
    simp [f]
  · apply Finset.prod_ne_zero_iff.mpr
    intro a _
    exact ne_of_gt (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _,
      sq_pos_of_ne_zero (hL a)⟩)

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Slice (D : Atlas n R E) where
  r : ℝ
  pos : 0 < r
  mark : Body → V
  isometry : ∀ P Q, NGon n P → NGon n Q → gap P R < r → gap Q R < r →
    ∀ g, ρ g (mark Q) = mark P → Congruent P Q
  invariants : ∀ F ∈ polys V, (∀ g z, F (ρ g z) = F z) →
    ∃ q : E → ℝ, ∀ P, NGon n P → gap P R < r → F (mark P) = q (D.p P)

theorem separates {D : Chart n R E} (A : Slice ρ D.toAtlas) : Separated D := by
  refine ⟨A.r, A.pos, ?_⟩
  intro P Q hp hq rp rq he
  by_contra h
  obtain ⟨F,hF,hi,h0,hn⟩ := polynomial ρ
    (fun g => mt (A.isometry P Q hp hq rp rq g) h)
  obtain ⟨q, eq⟩ := A.invariants F hF hi
  apply hn
  rw [eq Q hq rq, he, ← eq P hp rp, h0]

end Polygon.Orbit
