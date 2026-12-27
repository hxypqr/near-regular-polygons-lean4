import Polygon.OrbitFinite
import Polygon.OrbitMetricGeneral

/-! # Reducing the degree cutoff by decomposability

Only the finite list of transfers above the requested degree needs to
be expressed in the algebra of lower-degree invariants. For the
dihedral group this concerns the band n+1 through 2n. The theorem
below isolates this input from the polarization and Noether arguments.
-/

noncomputable section
namespace Polygon
namespace OrbitMetric
open Module

variable {G V I : Type} [Group G] [Fintype G] [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρ : G →* (V →ₗ[ℝ] V)) (b : Basis I ℝ (Dual ℝ V))

abbrev Low (G I : Type) [Fintype G] (m : ℕ) :=
  {a : Index G I // 0 < a.1.val ∧ a.1.val ≤ m}

def low (m : ℕ) (a : Low G I m) := generator ρ b a.val

def lower (d : ℕ) := {f : V → ℝ |
  (∀ g x, f (ρ g x) = f x) ∧ ∃ k < d, Grid.Degree k f}

def Reduces (m : ℕ) : Prop :=
  ∀ a : Index G I, m < a.1.val →
    generator ρ b a ∈ Algebra.adjoin ℝ (lower ρ a.1.val)

omit [Fintype I] [FiniteDimensional ℝ V] in
theorem low_degree (m : ℕ) : Degrees (low ρ b m) m := by
  intro a
  exact ⟨_,a.property.2,generator_scale ρ b a.val⟩

omit [Fintype I] [FiniteDimensional ℝ V] in
theorem low_invariant (m : ℕ) (i : Low G I m) (g : G) (z : V) :
    low ρ b m i (ρ g z) = low ρ b m i z := generator_inv ρ b i.val g z

omit [Fintype I] in
private theorem lower_mem (S : Subalgebra ℝ (V → ℝ)) {d : ℕ}
    (hd : d ≤ Fintype.card G)
    (h : ∀ a : Index G I, a.1.val < d → generator ρ b a ∈ S) :
    lower ρ d ⊆ S := by
  rintro f ⟨hi,k,hk,hf⟩
  have ht : transfer ρ f ∈ S := by
    apply packet_controls ρ S _ hf
    intro j hj L
    by_contra hn
    obtain ⟨Λ,hΛ,hker⟩ := Submodule.exists_le_ker_of_notMem
      (show packet ρ j L ∉ S.toSubmodule from hn)
    let Ξ := Λ.comp (transfer ρ)
    have hz (l : List (Dual ℝ V)) (hl : l.length ≤ j) (hb : ∀ w ∈ l, w ∈ Set.range b) :
        Wave.symbol Ξ j (0+l.sum) = 0 := by
      obtain ⟨u,hu⟩ := slots b j l hl hb
      rw [zero_add,← hu]
      exact hker (show generator ρ b ⟨⟨j,by omega⟩,u⟩ ∈ S.toSubmodule from
        h ⟨⟨j,by omega⟩,u⟩ (show j < d by omega))
    have hm : L ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq];exact Submodule.mem_top
    have hz' := Grid.simplex (Wave.symbol_degree Ξ j) hz L hm
    rw [zero_add] at hz'
    exact hΛ hz'
  rw [transfer_const ρ hi] at ht
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  change f ∈ S
  simpa only [inv_smul_smul₀ hc] using S.smul_mem ht ((Fintype.card G:ℝ)⁻¹)

set_option maxHeartbeats 550000 in
theorem generates_low {m : ℕ} (h : Reduces ρ b m) :
    Generates ρ (low ρ b m) := by
  let S := Algebra.adjoin ℝ (Set.range (low ρ b m))
  refine generates_of_packets ρ b (p := low ρ b m) (fun i => generator_poly ρ b i.val) ?_
  suffices ht : ∀ d : ℕ, ∀ a : Index G I, a.1.val = d → generator ρ b a ∈ S from
    fun a => ht _ a rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha
    by_cases hz : a.1.val = 0
    · have he : generator ρ b a = algebraMap ℝ (V → ℝ) (Fintype.card G : ℝ) := by
        funext x
        change generator ρ b a x = (Fintype.card G : ℝ)
        simp [generator,packet_apply,hz]
      rw [he]
      exact S.algebraMap_mem _
    rcases le_or_gt a.1.val m with hle|hgt
    · exact Algebra.subset_adjoin (s := Set.range (low ρ b m))
        ⟨⟨a,Nat.pos_of_ne_zero hz,hle⟩,rfl⟩
    · have hs : Algebra.adjoin ℝ (lower ρ a.1.val) ≤ S := by
        apply Algebra.adjoin_le
        exact lower_mem ρ b S (Nat.le_of_lt_succ a.1.isLt)
          (fun c hc => ih _ (hc.trans_eq ha) c rfl)
      exact hs (h a hgt)

/-- Whenever the high-degree transfers are decomposable as above, the
explicit low-degree list itself satisfies the half-order estimate. -/
theorem low_stability {n : ℕ} (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ)
    (h : Reduces ρ b n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖x‖ ≤ 1/2 → ‖y‖ ≤ 1/2 →
      ∃ g : G, ‖x - ρ g y‖^n ≤ C * gap (low ρ b n) x y :=
  generator_stability ρ (low ρ b n) hc ho (generates_low ρ b h)
    (low_invariant ρ b n) (low_degree ρ b n)

end OrbitMetric
end Polygon
