import Polygon.OrbitArmInterceptRoutes

/-! # Physical pulse comparisons suffice for all twist catalogs

Every label uses the actual trajectory and its own moving word. There
is no comparison of jets between distinct spellings, no separate marking
hypothesis, and no unproved assertion of exhaustiveness. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n m k : ℕ} [NeZero n] [NeZero m] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

def CircuitTest (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) (T : Layout n m) (hm : 4 ≤ m) :=
  ∀ S : Selection n (canonical h₅).available (Fin m), S.F = labels h₅ h₆ hK H T →
    ∀ {k : ℕ} (O : Fin k → Order n m (Fin m)) (hk : 0 < k)
      (hg : ∀ i, (O i).legal S.F), Complete S.F O → Routes hK h₅ S O →
      ∃ b : Cutoff, Hexagon.Packet.Away b ∧
        (family O S h₅ (by omega) hk hg).Approximation b hn hK

def CircuitData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) :=
  ∀ (d : ℕ) (hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    CircuitTest h₅ h₆ H hn hK T (by have := Nat.mul_pos hd (show 0 < n by omega); omega)

theorem circuit_twists (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (T : Layout n m) (hm : 4 ≤ m)
    (O : Fin k → Order n m (Fin m)) (hk : 0 < k)
    (hg : ∀ i, (O i).legal (labels h₅ h₆ hK H T)) (hc : Complete (labels h₅ h₆ hK H T) O)
    (h : ∀ U : Layout n m, T.SameFrame U → CircuitTest h₅ h₆ H hn hK U hm) :
    IntegerTwists hn hK (labels h₅ h₆ hK H T) O h₅ hm hk hg := by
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
  obtain ⟨b,hb,hb'⟩ := h U hU S hf O hk hg' hc'
    (routes h₅ h₆ hK H U S hf O (by omega) hc')
  exact ⟨b,hb,hb'⟩

section
variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

theorem CircuitData.catalogs (h : CircuitData h₅ h₆ H hn hK) : TwistCatalogs hn hK := by
  apply IntegerStrings.catalogs
  intro d hd hdn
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
      (fun U hu => h d hd hdn U (hu.1.symm.trans hc) (hu.2.1.symm.trans hj))
  have he : (F z).word = W true := congrArg W hz
  have h₁ : (F z).j = 0 := rfl
  have h₂ : (F z).b = b := congrFun ht z
  rwa [he,h₁,h₂] at hu

end

def PulseTest (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) (T : Layout n m) (hm : 4 ≤ m) :=
  ∀ S : Selection n (canonical h₅).available (Fin m), S.F = labels h₅ h₆ hK H T →
    ∀ {k : ℕ} (O : Fin k → Order n m (Fin m)) (hk : 0 < k)
      (hg : ∀ i, (O i).legal S.F), Complete S.F O → Routes hK h₅ S O →
      ∃ (b : Cutoff) (hb : Hexagon.Packet.Away b),
        NormalForm.Sectors.PulseWindows hn hK hb (family O S h₅ (by omega) hk hg)

def PulseData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) :=
  ∀ (d : ℕ) (hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    PulseTest h₅ h₆ H hn hK T (by have := Nat.mul_pos hd (show 0 < n by omega); omega)

theorem PulseTest.circuit {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}
    {T : Layout n m} {hm : 4 ≤ m} (h : PulseTest h₅ h₆ H hn hK T hm) :
    CircuitTest h₅ h₆ H hn hK T hm := by
  intro S hf k O hk hg hu hr
  obtain ⟨b,hb,hb'⟩ := h S hf O hk hg hu hr
  exact ⟨b,hb,hb'.approximation⟩

theorem twists (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (T : Layout n m) (hm : 4 ≤ m)
    (O : Fin k → Order n m (Fin m)) (hk : 0 < k)
    (hg : ∀ i, (O i).legal (labels h₅ h₆ hK H T)) (hc : Complete (labels h₅ h₆ hK H T) O)
    (h : ∀ U : Layout n m, T.SameFrame U → PulseTest h₅ h₆ H hn hK U hm) :
    IntegerTwists hn hK (labels h₅ h₆ hK H T) O h₅ hm hk hg := by
  exact circuit_twists h₅ h₆ H T hm O hk hg hc (fun U hu => (h U hu).circuit)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

theorem PulseData.catalogs (h : PulseData h₅ h₆ H hn hK) : TwistCatalogs hn hK := by
  exact CircuitData.catalogs (h₅:=h₅) (h₆:=h₆) (H:=H)
    (fun d hd hdn T hc ht => (h d hd hdn T hc ht).circuit)

end Polygon.Transfer.Shear.Core.Arms
