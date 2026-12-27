import Polygon.HeatSpectrumAxis
import Polygon.AllOrderMomentBand

/-! # Recovering every mirror moment at a prescribed order

For order d the two strings each have 2dn strips. No comparison between d and
n enters the geometry. Only the requested set of wave estimates changes. -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark OrbitMark.Closing Order
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {d : ℕ}

theorem IntegerStrings.bandAt (h₆ : n ≠ 6)
    (h : ∃ (j : Fin n) (W : Word ↥(space n)) (S : Set ℕ),
      S.Infinite ∧ ∀ b ∈ S, Nonempty (IntegerStrings hn hR d b j W)) :
    BandAt hn hR d := by
  obtain ⟨j,W,S,hs,hS⟩ := h
  obtain ⟨a,ha⟩ := hs.nonempty
  obtain ⟨C⟩ := hS a ha
  have hp (b) (hb : b ∈ S) := (hS b hb).some.positive
  refine ⟨chordModel j W C.untwisted S hs hp,?_⟩
  intro b u hv choice
  obtain ⟨a',ha',rfl⟩ := hv.1
  obtain ⟨C'⟩ := hS a' ha'
  exact (C'.catalog C.untwisted S hs hp hv.2.2 choice).residues h₆ d

end Polygon.Transfer.Shear

namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n : ℕ} [NeZero n] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

def AxisAt (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) (d : ℕ) : Prop :=
  ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    ∀ S : Selection n (canonical h₅).available (Fin (4*(d*n)+3)),
      S.F = labels h₅ h₆ hK H T →
      ∀ {k : ℕ} (O : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k)
        (hg : ∀ i, (O i).legal S.F), Complete S.F O → IsolatedWindow h₅ hK S O →
        NormalForm.Sectors.AxisEstimates hn hK
          (family O S h₅ (by omega) hk hg)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

variable {d : ℕ}

theorem AxisData.at_degree (h : AxisData h₅ h₆ H hn hK) (hd : 0 < d) (hk : d ≤ n) :
    AxisAt h₅ h₆ H hn hK d := h d hd hk

theorem AxisAt.band (h : AxisAt h₅ h₆ H hn hK d) (hd : 0 < d) : BandAt hn hK d := by
  apply IntegerStrings.bandAt h₆
  let z := Fin.last (4*(d*n)+2)
  refine ⟨0,W true,{b | templates n d b}, many_templates h₅ h₆ d,?_⟩
  intro b hb
  obtain ⟨T,hc,hj,ht⟩ := hb
  let F := labels h₅ h₆ hK H T
  have hz : T.chord z = true := by simp [hc,chordAt,z]
  have hs (i : Fin (4*(d*n)+3)) (hi : i ≠ z) : T.chord i = false := by
    simp [hc,chordAt,show i ≠ Fin.last (4*(d*n)+2) from hi]
  have hu : Nonempty (IntegerStrings hn hK d (F z).b (F z).j (F z).word) := by
    refine IntegerStrings.of_all h₅ hd F hz hs
      (fun i hi => labels_strip h₅ h₆ hK H T hn i (hs i hi)) ?_
    intro k O hk hg hi ha
    exact circuit_twists h₅ h₆ H T (by have := Nat.mul_pos hd (show 0 < n by omega);omega)
      O hk hg ⟨hi,ha⟩
      (by
        intro U hu S hf l O' hl hg' hc' _
        obtain ⟨I⟩ := isolated_window h₅ h₆ hK H U S hf O' (by omega) hc'
        have ht' := h U (hu.1.symm.trans hc) (hu.2.1.symm.trans hj) S hf O' hl hg' hc' I
        obtain ⟨c,hc₁,hc₂⟩ := ht'.truncated.approximation I (by omega) hl hg'
        exact ⟨c,hc₁,hc₂⟩)
  have he : (F z).word = W true := congrArg W hz
  have h₁ : (F z).j = 0 := rfl
  have h₂ : (F z).b = b := congrFun ht z
  rwa [he,h₁,h₂] at hu

end Polygon.Transfer.Shear.Core.Arms
