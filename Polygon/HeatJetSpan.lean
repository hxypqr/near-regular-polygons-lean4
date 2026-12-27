import Polygon.HeatJetSpanTime
import Polygon.HeatJetSpanTransfer
import Polygon.HeatLocateTwo
import Polygon.AllOrderMomentGrid

/-! # Spanning the entire space of invariant heat jets

Highest-degree detection on powers is equivalent to spanning through all
orders up to the chosen one. The spectral transfer acts directly on the
full invariant jet space at the required order. Strict positivity at one
positive time handles the constant term. -/

noncomputable section
namespace Polygon.HeatJetSpan
open Module OrbitMark OrbitFactor Tail Filter Topology Finset Real
variable {n : ℕ} [NeZero n] {R : Body}

def Detects (hn : 3 ≤ n) (hR : Regular n R) (d : ℕ) : Prop :=
  ∀ Λ : Dual ℝ (↥(space n) → ℝ),
    (∀ f (g : DihedralGroup n), Λ (f ∘ action n g) = Λ f) →
    (∀ t, 0 < t → Λ (Wave.jet d (full hn hR t)) = 0) →
    ∀ ξ : Dual ℝ ↥(space n), Wave.symbol Λ d ξ = 0

theorem detects_zero (hn : 3 ≤ n) (hR : Regular n R) : Detects hn hR 0 := by
  intro Λ _ hz ξ
  have hu : 0 < full hn hR 1 0 := by
    unfold full U
    have ht := HeatSample.heat_strict_pos (body hn hR 0) (show (0:ℝ) < 1 by norm_num)
    positivity
  have he : Wave.jet 0 (full hn hR 1) = full hn hR 1 0 • Wave.power 0 ξ := by
    funext x
    simp [Wave.jet,Wave.part,Wave.power,iteratedFDeriv_zero_apply]
  have h := hz 1 one_pos
  rw [he,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hu.ne'

theorem span_of_detects (hn : 3 ≤ n) (hR : Regular n R) (k : ℕ)
    (h : ∀ d, 0 < d → d ≤ k → Detects hn hR d)
    {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Submodule.span ℝ (raw hn hR k '' I) = polynomials n k := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact raw_mem hn hR k (hp ht)
  intro f hf
  by_contra hnot
  obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  let M := L.comp (polynomials n k).subtype
  have hM : M ≠ 0 := fun e => hL (DFunLike.congr_fun e ⟨f,hf⟩)
  obtain ⟨P,hP,hinv⟩ := Wave.presentation_of_quotient (symmetry n)
    (LinearMap.id : polynomials n k →ₗ[ℝ] polynomials n k) (fun x => ⟨x,rfl⟩)
  obtain ⟨d,hd,⟨ξ,hξ⟩,htop⟩ := P.highest hM
  apply hξ
  have hd' : Detects hn hR d := by
    rcases d.eq_zero_or_pos with rfl | pos
    · exact detects_zero hn hR
    · exact h d pos hd
  apply hd' (M.comp P.project) _ _ ξ
  · intro q g
    exact congrArg M (hinv q g)
  · have hz := extend hn hR k ho hi hp (M.comp P.project) (by
      intro t ht
      let u : polynomials n k := ⟨raw hn hR k t,raw_mem hn hR k (hp ht)⟩
      change M (P.project u.val) = 0
      rw [hP]
      exact hker (Submodule.subset_span ⟨t,ht,rfl⟩))
    intro t ht
    rw [← Wave.apply_jet (M.comp P.project) hd htop]
    exact hz t ht

/-- The raw heat observations span the full degree-k invariant polynomial
space on any nonempty open set of positive times. The geometric band
hypotheses only need to hold through the requested degree. -/
theorem span_of_bands (hn : 3 ≤ n) (hR : Regular n R) (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (k : ℕ)
    (h : ∀ d, 0 < d → d ≤ k → Transfer.BandAt hn hR d)
    {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Submodule.span ℝ (raw hn hR k '' I) = polynomials n k := by
  refine span_of_detects hn hR k ?_ ho hi hp
  intro d hd hk Λ hinv hz
  exact (h d hd hk).powers h₅ h₆ hinv (moment_zero Λ hz)

end Polygon.HeatJetSpan
