import Polygon.OrbitDensityScaledAll

/-! # Scaled physical data imply the localized trace formula

The parameter a is chosen after the complete order and its isolated window.
Different twist experiments do not need to share a normalization. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n m k : ℕ} [NeZero n] [NeZero m] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

def ScaledCircuitTest (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) (T : Layout n m) (hm : 4 ≤ m) :=
  ∀ S : Selection n (canonical h₅).available (Fin m), S.F = labels h₅ h₆ hK H T →
    ∀ {k : ℕ} (O : Fin k → Order n m (Fin m)) (hk : 0 < k)
      (hg : ∀ i, (O i).legal S.F), Complete S.F O → IsolatedWindow h₅ hK S O →
      ∃ (C : Cutoff) (_ : Hexagon.Packet.Away C) (a : ℝ), a ≠ 0 ∧
        (family O S h₅ (by omega) hk hg).ScaledApproximation C hn hK a

def ScaledData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) :=
  ∀ (d : ℕ) (_hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    ∀ S : Selection n (canonical h₅).available (Fin (4*(d*n)+3)),
      S.F = labels h₅ h₆ hK H T →
      ∀ {k : ℕ} (O : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k)
        (hg : ∀ i, (O i).legal S.F), Complete S.F O → IsolatedWindow h₅ hK S O →
        ∃ (C : Cutoff) (_ : Hexagon.Packet.Away C) (a : ℝ), a ≠ 0 ∧
          (family O S h₅ (by omega) hk hg).ScaledApproximation C hn hK a

theorem scaled_twists (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (T : Layout n m) (hm : 4 ≤ m)
    (O : Fin k → Order n m (Fin m)) (hk : 0 < k)
    (hg : ∀ i, (O i).legal (labels h₅ h₆ hK H T)) (hc : Complete (labels h₅ h₆ hK H T) O)
    (h : ∀ U : Layout n m, T.SameFrame U → ScaledCircuitTest h₅ h₆ H hn hK U hm) :
    ScaledTwists hn hK (labels h₅ h₆ hK H T) O h₅ hm hk hg := by
  obtain ⟨B,hB⟩ := retwist h₅ h₆ hK H T
  refine ⟨B,fun x hx => ?_⟩
  obtain ⟨U,hU,hM⟩ := hB x hx
  refine ⟨labels h₅ h₆ hK H U,hM,labels_first h₅ h₆ hK H U,?_⟩
  intro S hf
  have hg' : ∀ i, (O i).legal S.F := by
    rw [hf]
    exact fun i => (hg i).relabel hM
  have hc' : Complete S.F O := by
    refine ⟨hc.1,fun Y hY => hc.2 Y ?_⟩
    rw [hf] at hY
    intro j
    have he (i) := (hM i).1
    have hj (i) := (hM i).2.1
    simp only [he,hj]
    exact hY j
  obtain ⟨I⟩ := isolated_window h₅ h₆ hK H U S hf O (by omega) hc'
  exact h U hU S hf O hk hg' hc' I

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

theorem ScaledData.catalogs (h : ScaledData h₅ h₆ H hn hK) : ScaledCatalogs hn hK := by
  apply ScaledStrings.catalogs
  intro d hd hdn
  let z := Fin.last (4*(d*n)+2)
  refine ⟨0,W true,{b | templates n d b}, many_templates h₅ h₆ d,?_⟩
  intro b hb
  obtain ⟨T,hc,hj,ht⟩ := hb
  let F := labels h₅ h₆ hK H T
  have hz : T.chord z = true := by simp [hc,chordAt,z]
  have hs (i : Fin (4*(d*n)+3)) (hi : i ≠ z) : T.chord i = false := by
    simp [hc,chordAt,show i ≠ Fin.last (4*(d*n)+2) from hi]
  have hu : Nonempty (ScaledStrings hn hK d (F z).b (F z).j (F z).word) := by
    refine ScaledStrings.of_all h₅ hd F hz hs
      (fun i hi => labels_strip h₅ h₆ hK H T hn i (hs i hi)) ?_
    intro k O hk hg hi ha
    exact scaled_twists h₅ h₆ H T (by have := Nat.mul_pos hd (show 0 < n by omega);omega)
      O hk hg ⟨hi,ha⟩
      (fun U hu => h d hd hdn U (hu.1.symm.trans hc) (hu.2.1.symm.trans hj))
  have he : (F z).word = W true := congrArg W hz
  have h₁ : (F z).j = 0 := rfl
  have h₂ : (F z).b = b := congrFun ht z
  rwa [he,h₁,h₂] at hu

theorem ScaledData.traceFormula (h : ScaledData h₅ h₆ H hn hK) :
    TraceFormula hn hK := h.catalogs.traceFormula h₆

theorem ScaledData.generation (h : ScaledData h₅ h₆ H hn hK) :
    Generation ((Tail.marked_estimates hn hK).marked.fullRow (Dihedral.invariants hn)) n :=
  h.traceFormula.generation (Tail.marked_contours hn hK)
    (Tail.marked_estimates hn hK).marked h₅ h₆

end Polygon.Transfer.Shear.Core.Arms
