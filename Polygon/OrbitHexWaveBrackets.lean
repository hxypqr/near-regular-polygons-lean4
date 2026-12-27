import Polygon.OrbitHexWaveLocal
import Polygon.TailGram
import Polygon.TailSimilarity

/-! Four angularly localized strict brackets. Two Hilbert-Schmidt
norms and two operator norms suffice. No finite dimension or separation
of the angular centers is used in the trace estimate. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real Tail Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (b : HilbertBasis ℕ ℂ F)

def Entries (D : Operators F) (X : HS) : Prop :=
  ∀ i j, X (i,j) = ⟪b i,D (b j)⟫_ℂ

def trace (D : Operators F) : ℂ := ∑' i, ⟪b i,D (b i)⟫_ℂ

variable {b} {D E : Operators F} {X Y : HS}

omit [CompleteSpace F] in
lemma Entries.left (h : Entries b D X) (A : Operators F) :
    Entries b (A * D) (leftCLM b A X) := by
  intro i j
  have hc : col b X j = D (b j) := by
    apply coord_ext b
    intro k
    rw [col_coeff,h]
  change ⟪b i,A (col b X j)⟫_ℂ = _
  rw [hc]
  rfl

lemma Entries.trace (h : Entries b D X) (h' : Entries b E Y) :
    trace b (D * E) = tracePair Y X := by
  have hh := tracePair_sum Y X
  rw [← hh.tsum_eq,hh.summable.tsum_prod,Strict.trace]
  apply tsum_congr
  intro i
  have he := b.tsum_inner_mul_inner (adjoint D (b i)) (E (b i))
  simp only [adjoint_inner_left] at he
  exact he.symm.trans (tsum_congr fun j => by rw [Prod.swap_prod_mk,h,h',mul_comm])

lemma Entries.bound (h : Entries b D X) (h' : Entries b E Y) (A B : Operators F) :
    ‖Strict.trace b ((A * D) * (B * E))‖ ≤ (‖B‖ * ‖Y‖) * (‖A‖ * ‖X‖) := by
  rw [(h.left A).trace (h'.left B)]
  exact (tracePair_bound _ _).trans
    (mul_le_mul (left_bound b B Y) (left_bound b A X) (norm_nonneg _) (by positivity))

structure Pair (b : HilbertBasis ℕ ℂ F) (h C : ℝ) where
  before : Operators F
  after : Operators F
  window : Operators F
  other : Operators F
  matrix : HS
  entries : Entries b other matrix
  bounded₁ : ‖before‖ ≤ C
  bounded₂ : ‖after‖ ≤ C
  angular : ‖window‖ ≤ C * h^((7:ℝ)/16)
  radial : ‖matrix‖ ≤ C * h^(-(1:ℝ)/16)

namespace Pair
variable {h C : ℝ} (P : Pair b h C)

def outer := P.before * P.window * P.after
def block := P.outer * P.other

lemma estimate (hh : 0 < h) :
    ‖P.outer‖ * ‖P.matrix‖ ≤ C^4 * h^((3:ℝ)/8) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans P.bounded₁
  have hx := (norm_mul_le _ _).trans (mul_le_mul P.bounded₁ P.angular
    (norm_nonneg _) hc)
  have hy := (norm_mul_le _ _).trans (mul_le_mul hx P.bounded₂ (norm_nonneg _) (by positivity))
  refine (mul_le_mul hy P.radial (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [show (3:ℝ)/8 = 7/16 + -1/16 by norm_num,Real.rpow_add hh]
  ring

theorem four (Q : Pair b h C) (hh : 0 < h) :
    ‖Strict.trace b (P.block * Q.block)‖ ≤ C^8 * h^((3:ℝ)/4) := by
  refine (P.entries.bound Q.entries P.outer Q.outer).trans ?_
  refine (mul_le_mul (Q.estimate hh) (P.estimate hh) (by positivity) (by positivity)).trans
    (le_of_eq ?_)
  rw [show (3:ℝ)/4 = 3/8 + 3/8 by norm_num,Real.rpow_add hh]
  ring

end Pair

def Angular (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (b : HilbertBasis ℕ ℂ E) (P Q : Pair b h C),
      f h s = trace b (P.block * Q.block)

theorem Angular.rate {f : ℝ → ℝ → ℂ} (H : Angular f) : Rate (3/4) f := by
  obtain ⟨C,hC⟩ := H
  refine ⟨C^8,?_⟩
  filter_upwards [hC,self_mem_nhdsWithin] with h he hh s hs
  obtain ⟨E,m,n,c,b,P,Q,hz⟩ := he s hs
  rw [hz]
  exact P.four Q hh

end Polygon.Hexagon.Packet.Strict
