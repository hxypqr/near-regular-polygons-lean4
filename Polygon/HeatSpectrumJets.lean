import Polygon.HeatSpectrumClosed
import Polygon.HeatJetTheorem

/-! # Linear spanning by the heat jets in every prescribed degree

The two strings depend on the degree through their length. For the
nonhexagonal experiments one can run the physical construction anew
at any positive degree, without imposing a bound by the number of sides.
-/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n m : ℕ} [NeZero n] [NeZero m] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

theorem all_scaled_tests (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) (T : Layout n m) (hm : 4 ≤ m) :
    ScaledCircuitTest h₅ h₆ H hn hK T hm := by
  intro S _ k O hk hg hc I
  obtain ⟨U,A,ha,hr,hh⟩ := all_markings hn I (by omega) hk hg
  have hu := U.register _ _ hh (fun _ hE _ hw hp _ J i => U.physical_timed hw hp J hE ha i)
  have hw := NormalForm.Sectors.Unfold.Scan.marked (by omega) hk hg hc hr hu
  have hn' := Mark.multiplicity_pos h₅ S
  exact ⟨U.grid.C,U.grid.hc,_,inv_ne_zero (Nat.cast_ne_zero.mpr hn'.ne'),U.physical hr hw⟩

theorem strings_at (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) {d : ℕ} (hd : 0 < d) :
    ∃ (j : Fin n) (V : Word ↥(space n)) (S : Set ℕ),
      S.Infinite ∧ ∀ b ∈ S, Nonempty (ScaledStrings hn hK d b j V) := by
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
      (fun U _ => all_scaled_tests h₅ h₆ H hn hK U (by have := Nat.mul_pos hd (show 0 < n by omega);omega))
  have he : (F z).word = W true := congrArg W hz
  have h₁ : (F z).j = 0 := rfl
  have h₂ : (F z).b = b := congrFun ht z
  rwa [he,h₁,h₂] at hu


end Polygon.Transfer.Shear.Core.Arms

namespace Polygon.Transfer
open Real Filter Topology Module OrbitMark OrbitMark.Closing OrbitFactor Wave Shear Shear.Order
variable {n d : ℕ} [NeZero n] {R : Body}

theorem scaled_degree (hn : 3 ≤ n) (hR : Regular n R) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (hd : 0 < d) :
    ∃ D : Physical n, ∀ b u, D.toDevelopment.domain.valid b u →
      ∀ choice : Fin d → Mirror.Site n → ℤ, Nonempty (ResidueData hn hR d u (D.target hn b u choice)) := by
  obtain ⟨j,W,S,hs,hS⟩ := Core.Arms.strings_at h₅ h₆ (Core.Arms.physicalWords_spec h₅) hn hR hd
  obtain ⟨a,ha⟩ := hs.nonempty
  obtain ⟨C⟩ := hS a ha
  have hp (b) (hb : b ∈ S) := (hS b hb).some.positive
  refine ⟨chordModel j W C.untwisted S hs hp,?_⟩
  intro b u hv choice
  obtain ⟨a',ha',rfl⟩ := hv.1
  obtain ⟨C'⟩ := hS a' ha'
  exact (C'.catalog C.untwisted S hs hp hv.2.2 choice).residues h₆ d

theorem detects_all_degrees (hn : 3 ≤ n) (hR : Regular n R) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (hd : 0 < d) : HeatJetSpan.Detects hn hR d := by
  intro Λ hΛ hz η
  have hwave := HeatJetSpan.moment_zero Λ hz
  obtain ⟨D,hD⟩ := scaled_degree hn hR h₅ h₆ hd
  obtain ⟨c,hc⟩ := (D.toDevelopment.family h₅).configuration hn h₅ h₆ d
    (fun ζ => Wave.symbol Λ d ζ = 0) (by
      intro b u hv choice
      obtain ⟨C⟩ := hD b u hv choice
      have hx := (C.layout (Tail.marked_estimates hn hR)).isolate h₅ h₆ hv.2.2 hΛ hwave
      simp only [D.target_eq hn h₅] at hx
      exact hx)
  exact Mirror.interpolate h₅ h₆ c.generic c.transverse (Wave.symbol_degree Λ d) c.copies
    (Wave.symbol_homogeneous Λ d) hc η

end Polygon.Transfer

namespace Polygon.HeatJetSpan
variable {n : ℕ} [NeZero n] {R : Body} {I : Set ℝ}

/-- Every degree is allowed, including degrees greater than n. -/
theorem all_degrees (hn : 3 ≤ n) (hR : Regular n R) (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (k : ℕ)
    (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Submodule.span ℝ (raw hn hR k '' I) = polynomials n k :=
  span_of_detects hn hR k (fun _ hd _ => Transfer.detects_all_degrees hn hR h₅ h₆ hd) ho hi hp

end Polygon.HeatJetSpan
