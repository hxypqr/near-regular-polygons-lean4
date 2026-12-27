import Polygon.OrbitHexWaveLeaves

/-! # Successive continuation on a non-Cartesian family of twists

The admissible set for the next outer exponent may depend on every
previous choice. Multipliers clearing denominators may vanish at the
accumulation point.
-/
noncomputable section
namespace Polygon.Transfer
open Filter Topology Set Module Tail OrbitMark OrbitMark.Closing OrbitFactor Wave

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {d m : ℕ}

lemma BandProof.cancel {f : space n → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : BandProof hn hR d (c • f)) : BandProof hn hR d f := by
  simpa only [inv_smul_smul₀ hc] using BandProof.scale c⁻¹ h

theorem BandProof.prefixes (F : (ℕ → ℝ) → space n → ℝ)
    (good : ℕ → (ℕ → ℝ) → Prop)
    (step : ∀ k < m, ∀ p, good k p →
      ∃ (I : Set ℝ) (z : ℝ) (G : ℝ → space n → ℝ) (c : ℝ → ℝ),
        IsPreconnected I ∧ z ∈ I ∧ p k ∈ I ∧ c (p k) ≠ 0 ∧
        (∀ t ∈ I, Grid.Degree d (G t)) ∧
        (∀ x, AnalyticOnNhd ℝ (fun t => G t x) I) ∧
        G (p k) = c (p k) • F p ∧
        ∃ᶠ t in 𝓝[≠] z, t ∈ I ∧ good (k+1) (Function.update p k t) ∧
          G t = c t • F (Function.update p k t))
    (leaves : ∀ p, good m p → BandProof hn hR d (F p)) :
    ∀ p, good 0 p → BandProof hn hR d (F p) := by
  suffices aux : ∀ r k : ℕ, k + r = m → ∀ p, good k p → BandProof hn hR d (F p) from
    aux m 0 (zero_add m)
  intro r
  induction r with
  | zero =>
    intro k hk
    rw [Nat.add_zero] at hk
    subst k
    exact leaves
  | succ r ih =>
    intro k hk p hp
    obtain ⟨I,z,G,c,hI,hz,ht,hc,hd,ha,he,hb⟩ := step k (by omega) p hp
    apply BandProof.cancel hc
    rw [← he]
    let B := {t : ℝ | good (k+1) (Function.update p k t) ∧
      G t = c t • F (Function.update p k t)}
    refine BandProof.extend (f := G) (B := B) hI hz ht hd ha ?_ ?_
    · exact hb.mono fun _ h => ⟨h.2,h.1⟩
    · intro t h
      obtain ⟨ht',hG⟩ := h
      rw [hG]
      exact BandProof.scale _ (ih (k+1) (by omega) _ ht')

end Polygon.Transfer
