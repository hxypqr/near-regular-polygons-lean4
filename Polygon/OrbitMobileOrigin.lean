import Polygon.OrbitMobileMassIntegral
import Polygon.OrbitMobileFrozen

/-! # Exact reconstruction of the reference coefficient by signed erasures

Each circuit carries its own continuous family of sampled basepoints.
The period enters exactly once after summing over all registered words,
including schedules with erased sites. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open scoped Classical
variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    (B : CircuitFamily n r k) {P : Subdivision hn hR B.L} {Y : Mesh P} {Z : Slab}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)} {ℓ : ℝ}

structure Origins (Y : Mesh P) (ℓ : ℝ) where
  X : Fin k → ℝ → Fin (P.n+1) → Plane
  hX : ∀ i, ContinuousOn (X i) (Icc 0 B.L)
  hx : ∀ i, ∀ᵐ t ∂volume.restrict (Icc 0 B.L), (∀ l, X i t l ∈ R.pts) ∧ Clear n ℓ (X i t)

variable (F : Mobile Y Z) (H : ∀ E, Isolated E → Synced E (T E))
    (A : Origins B Y ℓ) (C : Cutoff) (x : space n)

def amount (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (T E)) (s : ℝ) : ℂ :=
  ∑ i : Fin k, (∫ t in Icc 0 B.L, F.registered H ℓ 0 E w (A.X i t)) •
    (CircuitFamily.scalar r 1 * (B.W i • profile C (B.first i (s • x))))

theorem amount_zero {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (T E)}
    (hw : ¬∀ l, ¬Y.nearTip ℓ (w l)) (s : ℝ) :
    amount B F H A C x E w s = 0 := by
  push Not at hw
  obtain ⟨l,hl⟩ := hw
  have hz (i : Fin k) (t : ℝ) : F.registered H ℓ 0 E w (A.X i t) = 0 := by
    unfold registered
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ l)
      exact if_pos hl
    exact rfl
  simp [amount,hz]

theorem registered_density_sum (v : Fin k → ℂ) :
    (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
      ∑ w : Y.SlotWord (T E), ∑ i, (∫ t in Icc 0 B.L,
        F.registered H ℓ 0 E w (A.X i t)) • v i) =
      B.L • ∑ i, v i := by
  let m (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (T E)) (i : Fin k) :=
    ∫ t in Icc 0 B.L, F.registered H ℓ 0 E w (A.X i t)
  have he (i : Fin k) : B.L • v i =
      ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
        ∑ w : Y.SlotWord (T E), m E w i • v i := by
    have hm : ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
        ∑ w : Y.SlotWord (T E), m E w i = B.L :=
      F.signed_integral H F.ready.self_of_nhds B.pos.le (A.hX i) (A.hx i)
    conv_lhs => rw [← hm]
    simp only [Finset.sum_smul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_neg,Complex.ofReal_one,mul_assoc,Finset.mul_sum]
  rw [Finset.smul_sum,Finset.sum_congr rfl (fun i _ => he i),
    Finset.sum_comm (s:=Finset.univ)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm (s:=Finset.univ)]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun i w => m E w i • v i)]

theorem amount_sum (s : ℝ) :
    (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
      ∑ w : Y.SlotWord (T E), amount B F H A C x E w s) = B.frozen C (s • x) := by
  unfold amount
  rw [registered_density_sum B F H A (fun i =>
      CircuitFamily.scalar r 1 * (B.W i • profile C (B.first i (s • x)))),
    ← Finset.mul_sum,← smul_mul_assoc,CircuitFamily.frozen]
  congr 1
  rw [CircuitFamily.scalar,CircuitFamily.scalar,smul_smul,mul_one,mul_comm]

end Polygon.Transfer.NormalForm.Sectors.Mobile
