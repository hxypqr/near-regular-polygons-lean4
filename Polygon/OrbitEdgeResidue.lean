import Polygon.OrbitEdgeProjection
import Polygon.OrbitEdgeParameter
import Polygon.Generation

/-! # The last two pole residues on the marked space

Only the raw moment relation before the double pole, limits, and
placement data are inputs. The pole exclusions follow from genericity.
The surviving covectors are compared by actual dihedral copies.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Real Module Filter Topology OrbitFactor Wave

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

def amplitude (n : ℕ) := sin (beta n) / (2*(π-2*π/n))

omit [NeZero n] in
theorem amplitude_nonzero (hn : 5 ≤ n) : amplitude n ≠ 0 := by
  have hp : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hm : 2*π/n < π := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mpr
    ((mul_lt_mul_of_pos_right hp pi_pos).trans_eq (mul_comm _ _))
  exact div_ne_zero (beta_spec hn).2.2 (mul_pos (by norm_num) (sub_pos.mpr hm)).ne'

structure Residues (A : Invariants n ι) (a : ℝ → Row ι) (d : ℕ) (u : ℝ)
    (ζ : Dual ℝ ↥(space n)) where
  count : ℕ
  survivors : Finset (Fin count)
  regular : ℝ → Fin count → ℝ
  path : ℝ → Fin count → Dual ℝ ↥(space n)
  leading : Fin count → ℝ
  limiting : Fin count → Dual ℝ ↥(space n)
  relation : ∀ᶠ t in 𝓝[≠] (0:ℝ), A.presentationMap.project
    (moment (lastWeight (beta n) (amplitude n) (M n) u (fun i => i ∈ survivors) regular t)
      (path t) d) ∈ cycleSpan A.presentationMap a d
  weight_limit : ∀ i, Tendsto (fun t => regular t i) (𝓝[≠] 0) (𝓝 (leading i))
  covector_limit : ∀ i x, Tendsto (fun t => path t i x) (𝓝[≠] 0) (𝓝 (limiting i x))
  sign : ∃ c : ℝ, (∀ γ ∈ survivors, 0 ≤ c*leading γ) ∧ ∃ γ ∈ survivors, 0 < c*leading γ
  placement : ∀ γ ∈ survivors, ∃ g, limiting γ = ζ.comp (action n g)

variable {A : Invariants n ι} {a : ℝ → Row ι} {d : ℕ} {u : ℝ} {ζ : Dual ℝ ↥(space n)}

def Residues.finish (S : Residues A a d u ζ) (hn : 5 ≤ n) (hu : Mirror.Generic u) :
    FinalResidue A.presentationMap a d ζ where
  count := S.count
  β := beta n
  A := amplitude n
  M := M n
  u := u
  scale := (beta_spec hn).1
  beta_pos := (beta_spec hn).2.1
  sine := (beta_spec hn).2.2
  nonzero := amplitude_nonzero hn
  generic₀ := by rw [show u+1+u = 2*u+(1:ℤ) by push_cast;ring];exact pole_free hn hu 1
  generic₁ := by rw [show u+1+1+(u+1) = 2*u+(3:ℤ) by push_cast;ring];exact pole_free hn hu 3
  generic₂ := by rw [show u+1+(u+1) = 2*u+(2:ℤ) by push_cast;ring];exact pole_free hn hu 2
  survivors := S.survivors
  regular := S.regular
  path := S.path
  leading := S.leading
  limiting := S.limiting
  relation := S.relation
  weight_limit := S.weight_limit
  covector_limit := S.covector_limit
  sign := S.sign
  projected i hi := by
    obtain ⟨g,hg⟩ := S.placement i hi
    rw [hg,A.presentationMap_power]

end Closing
end OrbitMark
end Polygon
