import Polygon.OrbitDensityScaledPrefix

/-! # Physical tests with label-specific normalization

OrbitLabelledWeight and OrbitBandFirstOnly are applied after the observation
scale has been cancelled. No continuity of this scale is required. -/
noncomputable section
namespace Polygon.Transfer
open Real Finset OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms Wave
open scoped Classical

variable {n r k : ℕ} [NeZero n] [NeZero r] {ι : Type} [Fintype ι]
    {L : LabelData ι} {C : Circuit n r}

variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

theorem Process.labelled {B : CircuitFamily n r k} {b : Cutoff}
    (hb : Hexagon.Packet.Away b) {a : ℝ} (ha : a ≠ 0) (hs : B.ScaledApproximation b hn hR a)
    (A : ∀ i, L.Arrangement (B.circuits i)) (d : ℕ) :
    Process hn hR d (moment (fun i => ∏ e, (A i).factor e) B.first d) := by
  apply Process.cancel L.constant_ne
  have he : L.constant • moment (fun i => ∏ e, (A i).factor e) B.first d =
      moment B.W B.first d := by
    funext x
    change L.constant * ∑ i, (∏ e, (A i).factor e) * (B.first i x)^d =
      ∑ i, (B.circuits i).W * (B.first i x)^d
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(A i).physical_weight,mul_assoc]
  rw [he]
  exact hs.process hb ha d

end Polygon.Transfer

namespace Polygon.Transfer.Shear
open Real OrbitMark
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

namespace Order
variable {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {h₅ : 5 ≤ n} {hr : 3 ≤ r} {hk : 0 < k} {h : ∀ j, (D j).legal F}

def ScaledTest (F : Fin m → Label n A) (D : Fin k → Order n r (Fin m))
    (hn : 3 ≤ n) (hR : Regular n R) (h₅ : 5 ≤ n) (hr : 3 ≤ r) (hk : 0 < k)
    (h : ∀ j, (D j).legal F) :=
  ∀ (S : Selection n A (Fin m)) (hf : S.F = F), ∃ (b : Cutoff) (_ : Hexagon.Packet.Away b) (a : ℝ), a ≠ 0 ∧
    (family D S h₅ hr hk (by rw [hf]; exact h)).ScaledApproximation b hn hR a

theorem ScaledTest.band_first (H : ScaledTest F D hn hR h₅ hr hk h)
    (h₆ : n ≠ 6) (M : ∀ i, (F i).First) (d : ℕ)
    (q : Fin m → ℝ) (hq : RegularAt F D q) :
    Process hn hR d (expression D F d q) := by
  let i₀ := (D ⟨0,hk⟩).lab 0
  let G : ℕ → Label n A := fun i => if hi : i < m then F ⟨i,hi⟩ else F i₀
  have he : (fun i : Fin m => G i.val) = F := funext fun i => by simp [G,i.isLt]
  refine scaled_continuation F D h₅ h₆ (G := G) ?_ q hq
  intro p hp _
  obtain ⟨S,hs,ht⟩ := hp.selection h₅
  have hf : S.F = F := hs.trans he
  have hm : ∀ i, (S.F i).First := by rw [hf];exact M
  have hg : ∀ j, (D j).legal S.F := by rw [hf];exact h
  let B := family D S h₅ hr hk hg
  obtain ⟨b,hb,a,ha,htrace⟩ := H S hf
  have ht' := Process.labelled hb (B:=B) ha htrace
    (fun i => ((D i).realizes h₅ hr S (hg i)).arrangement h₅) d
  have hh : B.first = fun i => (D i).covector S.F S.t := by
    funext i
    ext x
    apply (B.lengths (by omega) i x).unique
    rw [covector_apply,← Equiv.sum_comp (D i).lab
      (fun j => (S.F j).form (S.t j) (action n ((D i).symm j)⁻¹ x))]
    change HasDerivAt (fun t : ℝ => totalLength (B.circuits i).legs (t • x)) _ _
    unfold totalLength
    apply HasDerivAt.fun_sum
    intro j _
    have hcopy := (D i).realizes h₅ hr S (hg i) j
    change Copy _ ((B.circuits i).legs j) _ _ at hcopy
    simp_rw [hcopy.pull,map_smul]
    exact hm ((D i).lab j) _ (S.pos _) (action n ((D i).symm ((D i).lab j))⁻¹ x)
  rw [hh] at ht'
  have hw : S.t = fun i => p i.val := funext ht
  have ht'' : Process hn hR d (expression D S.F d S.t) := ht'
  rw [hf,hw] at ht''
  exact ht''

end Order
end Polygon.Transfer.Shear
