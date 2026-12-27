import Polygon.OrbitCyclicFactors

/-! # Factoring the six directed interactions of a cyclic triple -/
noncomputable section
namespace Polygon.OrbitMark.Closing.CyclicArms
open Wave Finset
open scoped Classical

variable {ι Γ : Type} [Fintype ι] {l n : ℕ} {a b c : ι}

def six (a b c : ι) : Finset (ι × ι) :=
  {(a,b),(b,a),(b,c),(c,b),(a,c),(c,a)}

def exterior (a b c : ι) (G : ι × ι → ℝ) :=
  ∏ e ∈ univ \ six a b c, G e

lemma split_product (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (G : ι × ι → ℝ) :
    ∏ e, G e = G (a,b) * G (b,a) * (G (b,c) * G (c,b)) *
      (G (a,c) * G (c,a)) * exterior a b c G := by
  have he := prod_sdiff (f := G) (subset_univ (six a b c))
  rw [← he]
  unfold exterior
  conv_lhs =>
    rhs
    simp [six,hab,hab.symm,hbc,hbc.symm,hac,hac.symm]
  ring

def OnSide (P : CyclicArms ι l) (n : ℕ) (G : ι × ι → ℝ)
    (a b : ι) (u v : ℝ) : Prop :=
  G (a,b) = P.edge n a b u v ∧ G (b,a) = P.edge n b a v u

theorem product_junction (hl : 4 ≤ l) (hn : 5 ≤ n)
    (D : Γ → CyclicArms ι l) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (u t s : ℝ) (G : Γ → ι × ι → ℝ)
    (h₁ : ∀ i, (D i).OnSide n (G i) a b u (u+1+s))
    (h₂ : ∀ i, (D i).OnSide n (G i) b c (u+1+s) (u+t))
    (h₃ : ∀ i, (D i).OnSide n (G i) a c u (u+t)) :
    (fun i => ∏ e, G i e) =
      (junction hl D a b c hac).initial n u t s (fun i => exterior a b c (G i)) := by
  funext i
  rw [split_product hab hbc hac,(h₁ i).1,(h₁ i).2,(h₂ i).1,(h₂ i).2,(h₃ i).1,(h₃ i).2,
    (D i).pair hl hn,(D i).pair hl hn,(D i).pair hl hn]
  rfl

end Polygon.OrbitMark.Closing.CyclicArms
