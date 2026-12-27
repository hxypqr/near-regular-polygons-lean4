import Polygon.OrbitHexWaveRidgeBound
import Polygon.OrbitHexWaveLocal

/-! # The r + 1 strict passages at the order-dependent angular scale -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Tail Hexagon.Packet.Strict
open scoped InnerProductSpace

def target (r : ℕ) := (r:ℝ)/2-3/4
def angleExponent (r : ℕ) := 1/2-1/(4*((r:ℝ)+1))

/-- Each passage includes its preceding bounded transition. -/
structure Passage (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (h C α : ℝ) where
  before : Operators F
  D : Operators F
  input : F →ₗᵢ[ℂ] LpSpace (volume : Measure Point)
  output : F →ₗᵢ[ℂ] LpSpace (volume : Measure Point)
  K : Point → Point → ℂ
  law : Realized input output D K
  strip : Ridge K h (h^α) C
  bounded : ‖before‖ ≤ C

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {h C α : ℝ}

def Passage.op (P : Passage F h C α) := P.before * P.D

theorem Passage.op_norm (P : Passage F h C α) (hh : 0 < h) (hc : 0 < C) :
    ‖P.op‖ ≤ C^4 * h^α := by
  have he := P.law.norm (P.strip.rows hh hc) (by positivity)
  refine (norm_mul_le _ _).trans ((mul_le_mul P.bounded he (norm_nonneg _) hc.le).trans ?_)
  exact le_of_eq (by ring)

theorem Passage.hs (P : Passage F h C α) (b : HilbertBasis ℕ ℂ F)
    (hh : 0 < h) (hc : 0 < C) :
    ∃ A : HS, Entries b P.D A ∧ ‖A‖ ≤ C^3 * h^(α-1/2) := by
  obtain ⟨hi,hb⟩ := P.strip.total hh hc (by positivity)
  obtain ⟨A,hA,hB⟩ := P.law.matrix b (fun x => (P.strip.squares hh hc x).1) hi
  refine ⟨A,hA,le_of_sq_le_sq ((hB.trans hb).trans (le_of_eq ?_)) (by positivity)⟩
  rw [mul_pow,← pow_mul,← Real.rpow_mul_natCast hh.le,← Real.rpow_mul_natCast hh.le]
  rw [mul_div_assoc,← Real.rpow_sub_one hh.ne']
  norm_num
  rw [show (α-1/2)*2 = α*2-1 by ring]
  exact Or.inl rfl

def run (l : List (Passage F h C α)) := (l.map Passage.op).prod

theorem run_bound (l : List (Passage F h C α)) (hh : 0 < h) (hc : 0 < C) :
    ‖run l‖ ≤ (C^4 * h^α)^l.length := by
  induction l with
  | nil =>
    rw [List.length_nil,pow_zero]
    change ‖(1 : Operators F)‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  | cons a l ih =>
    rw [List.length_cons,pow_succ']
    change ‖a.op * run l‖ ≤ _
    exact (norm_mul_le _ _).trans (mul_le_mul (a.op_norm hh hc) ih (norm_nonneg _) (by positivity))

variable [CompleteSpace F] {r : ℕ}

/-- Two terminal passages supply Hilbert–Schmidt factors. The intervening
chains can be split at any position, including an empty chain. -/
theorem extra_bound (b : HilbertBasis ℕ ℂ F)
    (P Q : Passage F h C (angleExponent r)) (u v : List (Passage F h C (angleExponent r)))
    (hlen : u.length + v.length + 1 = r) (hh : 0 < h) (hc : 0 < C) :
    ‖trace b ((run u * P.op) * (run v * Q.op))‖ ≤
      (C^4)^(r+1) * h^(target r) := by
  obtain ⟨A,hA,hA'⟩ := P.hs b hh hc
  obtain ⟨B,hB,hB'⟩ := Q.hs b hh hc
  rw [Passage.op,Passage.op,← mul_assoc (run u),← mul_assoc (run v)]
  refine (hA.bound hB (run u * P.before) (run v * Q.before)).trans ?_
  have hu := (norm_mul_le (run u) P.before).trans
    (mul_le_mul (run_bound u hh hc) P.bounded (norm_nonneg _) (by positivity))
  have hv := (norm_mul_le (run v) Q.before).trans
    (mul_le_mul (run_bound v hh hc) Q.bounded (norm_nonneg _) (by positivity))
  refine (mul_le_mul (mul_le_mul hv hB' (norm_nonneg _) (by positivity))
    (mul_le_mul hu hA' (norm_nonneg _) (by positivity)) (by positivity)
    (by positivity)).trans (le_of_eq ?_)
  have hs : target r = angleExponent r * v.length + (angleExponent r-1/2) +
      (angleExponent r * u.length + (angleExponent r-1/2)) := by
    rw [show angleExponent r * v.length + (angleExponent r-1/2) +
      (angleExponent r * u.length + (angleExponent r-1/2)) =
        angleExponent r * ((u.length:ℝ)+v.length+1+1)-1 by ring,
      ← Nat.cast_add,← Nat.cast_succ,Nat.succ_eq_add_one,hlen]
    unfold target angleExponent
    field_simp
    ring
  rw [hs,Real.rpow_add hh,Real.rpow_add hh,Real.rpow_add hh (angleExponent r * u.length),
    Real.rpow_mul_natCast hh.le,Real.rpow_mul_natCast hh.le]
  rw [show r + 1 = u.length + v.length + 1 + 1 by omega]
  simp only [pow_add,mul_pow]
  ring

def Extra (r : ℕ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (b : HilbertBasis ℕ ℂ E)
      (P Q : Passage E h C (angleExponent r))
      (u v : List (Passage E h C (angleExponent r))),
      u.length + v.length + 1 = r ∧ f h s = trace b ((run u * P.op) * (run v * Q.op))

theorem Extra.rate {f : ℝ → ℝ → ℂ} (H : Extra r f) : Rate (target r) f := by
  obtain ⟨C,hc,hC⟩ := H
  refine ⟨(C^4)^(r+1),?_⟩
  filter_upwards [hC,self_mem_nhdsWithin] with h he hh s hs
  obtain ⟨E,m,n,c,b,P,Q,u,v,hl,hz⟩ := he s hs
  rw [hz]
  exact extra_bound b P Q u v hl hh hc

end Polygon.Transfer.NormalForm
