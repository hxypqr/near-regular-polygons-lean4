import Polygon.OrbitBandPhysical

/-! # Only the first length derivative is needed from a moving word -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

def Label.First (L : Label n A) : Prop :=
  ∀ a : ℕ, 0 < a → ∀ x : space n,
    HasDerivAt (fun s : ℝ => (L.leg a).length (s • x)) (L.form (L.angleAt a) x) 0

lemma Label.Motion.toFirst {L : Label n A} (M : L.Motion) (h₅ : 5 ≤ n) : L.First :=
  fun _ ha x => M.first h₅ ha x

namespace Order
variable {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {h₅ : 5 ≤ n} {hr : 3 ≤ r} {hk : 0 < k} {h : ∀ j, (D j).legal F}

/-- The continuation argument uses only the circuit sum with its uniform
error estimate. Localized stationary phase can be carried out before
calling this lemma. -/
def Approximate (F : Fin m → Label n A) (D : Fin k → Order n r (Fin m))
    (hn : 3 ≤ n) (hR : Regular n R) (h₅ : 5 ≤ n) (hr : 3 ≤ r) (hk : 0 < k)
    (h : ∀ j, (D j).legal F) :=
  ∀ (S : Selection n A (Fin m)) (hf : S.F = F), ∃ b : Cutoff, Hexagon.Packet.Away b ∧
    (family D S h₅ hr hk (by rw [hf]; exact h)).Approximation b hn hR

theorem Approximate.band_first (H : Approximate F D hn hR h₅ hr hk h)
    (h₆ : n ≠ 6) (M : ∀ i, (F i).First) (d : ℕ)
    (q : Fin m → ℝ) (hq : RegularAt F D q) :
    BandProof hn hR d (expression D F d q) := by
  let i₀ := (D ⟨0,hk⟩).lab 0
  let G : ℕ → Label n A := fun i => if hi : i < m then F ⟨i,hi⟩ else F i₀
  have he : (fun i : Fin m => G i.val) = F := funext fun i => by simp [G,i.isLt]
  refine continuation F D h₅ h₆ (G := G) ?_ q hq
  intro p hp _
  obtain ⟨S,hs,ht⟩ := hp.selection h₅
  have hf : S.F = F := hs.trans he
  have hm : ∀ i, (S.F i).First := by rw [hf];exact M
  have hg : ∀ j, (D j).legal S.F := by rw [hf];exact h
  let B := family D S h₅ hr hk hg
  obtain ⟨b,hb,htrace⟩ := H S hf
  have ht' := BandProof.labelled hb (B:=B) htrace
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
  have ht'' : BandProof hn hR d (expression D S.F d S.t) := ht'
  rw [hf,hw] at ht''
  exact ht''

theorem LocalTrace.band_first (H : LocalTrace F D hn hR h₅ hr hk h)
    (h₆ : n ≠ 6) (M : ∀ i, (F i).First) (d : ℕ)
    (q : Fin m → ℝ) (hq : RegularAt F D q) :
    BandProof hn hR d (expression D F d q) := by
  have ha : Approximate F D hn hR h₅ hr hk h := by
    intro S hf
    obtain ⟨b,hb,hw⟩ := H S hf
    exact ⟨b,hb,hw.approximation hb⟩
  exact ha.band_first h₆ M d q hq

end Order
end Polygon.Transfer.Shear
