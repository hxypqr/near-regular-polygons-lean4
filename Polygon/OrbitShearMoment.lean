import Polygon.OrbitShearArrangement
import Polygon.OrbitShearVariation

/-! The moment in angular variables. Its definition uses no moving
polygon or wave estimate. On physical labels the derivatives and
angular products agree with the labelled wave trace. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Finset Module OrbitMark OrbitMark.Closing Wave
variable {n r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
  {ι : Type} [Fintype ι] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

namespace Order
variable (O : Order n r ι) (F : ι → Label n A) (p : ι → ℝ)

def covector : Dual ℝ ↥(space n) :=
  ∑ i, ((F i).form (p i)).comp (action n (O.symm i)⁻¹)

omit [NeZero r] in
lemma covector_apply (x : space n) : O.covector F p x =
    ∑ i, (F i).form (p i) (action n (O.symm i)⁻¹ x) := by
  simp [covector]

def expression (D : Fin k → Order n r ι) (F : ι → Label n A) (d : ℕ)
    (p : ι → ℝ) : space n → ℝ :=
  moment (fun j => ∏ e, (D j).factor (fun i => (F i).chord) p e)
    (fun j => (D j).covector F p) d

variable {O} {S : Selection n A ι} {C : Circuit n r} {B : CircuitFamily n r k}

lemma Realizes.derivative (h : O.Realizes S C) (h₅ : 5 ≤ n)
    (M : ∀ i, (S.F i).Motion) (x : space n) :
    HasDerivAt (fun t : ℝ => totalLength C.legs (t • x)) (O.covector S.F S.t x) 0 := by
  rw [covector_apply,← Equiv.sum_comp O.lab
    (fun i => (S.F i).form (S.t i) (action n (O.symm i)⁻¹ x))]
  unfold totalLength
  apply HasDerivAt.fun_sum
  intro j _
  have hh := (M (O.lab j)).first h₅ (S.pos (O.lab j)) (action n (O.symm (O.lab j))⁻¹ x)
  simp_rw [(h j).pull,map_smul]
  exact hh

lemma Realizes.first {j : Fin k} (h : O.Realizes S (B.circuits j)) (h₅ : 5 ≤ n)
    (M : ∀ i, (S.F i).Motion) :
    B.first j = O.covector S.F S.t := by
  ext x
  exact (B.lengths (by omega) j x).unique (h.derivative h₅ M x)

theorem physical {b : Cutoff} (h₅ : 5 ≤ n) (hb : Hexagon.Packet.Away b)
    (hs : B.Approximation b hn hR) (D : Fin k → Order n r ι)
    (h : ∀ i, (D i).Realizes S (B.circuits i)) (M : ∀ i, (S.F i).Motion) (d : ℕ) :
    BandProof hn hR d (expression D S.F d S.t) := by
  have ht := BandProof.labelled hb hs (fun i => (h i).arrangement h₅) d
  have he : B.first = fun i => (D i).covector S.F S.t :=
    funext fun i => (h i).first h₅ M
  rw [he] at ht
  exact ht

end Order

/-- The index set and signed placements are fixed before extension.
Only the selected twists, the geometric circuits and the local wave
estimate depend on the current point of the admissible family. -/
theorem Prefix.physical {m : ℕ} {F : ℕ → Label n A} {p : ℕ → ℝ}
    (hp : Prefix F m p) (h₅ : 5 ≤ n) (D : Fin k → Order n r (Fin m))
    (M : ∀ i : Fin m, (F i.val).Motion)
    (hw : ∀ S : Selection n A (Fin m), S.F = (fun i => F i.val) →
      ∃ (B : CircuitFamily n r k) (b : Cutoff), Hexagon.Packet.Away b ∧
        B.Approximation b hn hR ∧ ∀ j, (D j).Realizes S (B.circuits j))
    (d : ℕ) :
    BandProof hn hR d
      (Order.expression D (fun i => F i.val) d (fun i => p i.val)) := by
  obtain ⟨S,hf,ht⟩ := hp.selection h₅
  obtain ⟨B,b,hb,hs,h⟩ := hw S hf
  have hm : ∀ i, (S.F i).Motion := by rw [hf]; exact M
  have he := Order.physical h₅ hb hs D h hm d
  have ht' : S.t = fun i => p i.val := funext ht
  rwa [hf,ht'] at he

end Polygon.Transfer.Shear
