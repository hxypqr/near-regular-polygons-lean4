import Polygon.HeatJetSpan

/-! # Exact dual criterion for full spanning -/

noncomputable section
namespace Polygon.HeatJetSpan
open Module OrbitMark OrbitFactor Tail Filter Topology Finset Real
variable {n : ℕ} [NeZero n] {R : Body}

/-- Conversely, spanning at one degree implies the power test at that degree. -/
theorem detects_of_span (hn : 3 ≤ n) (hR : Regular n R) (d : ℕ)
    {I : Set ℝ} (hp : I ⊆ Set.Ioi 0)
    (hs : Submodule.span ℝ (raw hn hR d '' I) = polynomials n d) :
    Detects hn hR d := by
  intro Λ hinv hz ξ
  have hk : polynomials n d ≤ Λ.ker := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    change Λ (raw hn hR d t) = 0
    rw [raw_eq hn hR d (hp ht),map_smul,hz t (hp ht),smul_zero]
  let p := Wave.power d ξ
  let q := ∑ g : DihedralGroup n, p ∘ action n g
  have hq : q ∈ polynomials n d := by
    refine mem_polynomials.mpr ⟨?_,?_⟩
    · change q ∈ Wave.jets ↥(space n) d
      apply Submodule.sum_mem
      exact fun g _ => Wave.power_degree d (ξ.comp (action n g))
    · intro g
      funext x
      have he := Equiv.sum_comp (Equiv.mulRight g)
        (fun a : DihedralGroup n => p (action n a x))
      simpa only [q,Finset.sum_apply,Function.comp_apply,Equiv.coe_mulRight,map_mul,
        Module.End.mul_apply] using he
  have he : Λ q = 0 := hk hq
  simp only [q,map_sum,hinv,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

theorem span_iff_detects (hn : 3 ≤ n) (hR : Regular n R) (k : ℕ)
    {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    (∀ j ≤ k, Submodule.span ℝ (raw hn hR j '' I) = polynomials n j) ↔
      ∀ d, 0 < d → d ≤ k → Detects hn hR d :=
  ⟨fun h d _ hd => detects_of_span hn hR d hp (h d hd),
   fun h j hj => span_of_detects hn hR j (fun d hd h' => h d hd (h'.trans hj)) ho hi hp⟩

end Polygon.HeatJetSpan
