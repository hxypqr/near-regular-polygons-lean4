import Polygon.OrbitHexWaveSommerfeldImageControl

/-! Rapid decay for the integral of a single developed word follows
from a two-leg bound at any one site of this word. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} (Y : Mesh P) {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {G : ℝ → ℝ → Pulse S} {x : space N}

def PairBound (C D : Cutoff) (x : space N) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (i : Fin (S.degree+1)) (G : ℝ → ℝ → Pulse S) :=
  ∀ q : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ X Q,
    Y.imageOuter C D (domain hn hR x h s) h S w i (G h s) X Q ≠ 0 →
      ‖∫ y in interior (domain hn hR x h s).pts, Y.imagePair S w i (G h s) X Q y‖ ≤ M*h^q

theorem image_pair_rate (H : Surrounds D C) (hm : MeasurablePulses G)
    (hb : BoundedPulses G) (he : Y.PairBound C D x S w i G) (q : ℝ) :
    Rate q (fun h s => Y.imageIntegral C D (domain hn hR x h s) h S w (G h s)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt q
  apply Rate.lower _ hk.le
  let n := 2*(S.degree+1)
  obtain ⟨A,hA,ha⟩ := Y.image_control i H hb w
  obtain ⟨B,hB,hb'⟩ := he (k+n)
  let J := ∫ X, Y.siteMass S X
  let F := ∫ Q, ‖slotFrequency S C D Q‖
  refine ⟨J * F * (A*B),?_⟩
  filter_upwards [ha,hb',Y.image_admissible C D S w hm hb,self_mem_nhdsWithin]
    with h h₁ h₂ h₃ hh s hs
  change 0 < h at hh
  let K := domain hn hR x h s
  rw [Y.image_slice C D K h S w i _ (h₃ s hs K),Real.rpow_natCast]
  have hf := (slotFrequency_integrable S C D).norm
  have hj := Y.siteMass_integrable S
  have hd : J * F * (A*B) * h^k = ∫ Q, J * ‖slotFrequency S C D Q‖ * (A*B*h^k) := by
    rw [integral_mul_const,integral_const_mul,mul_assoc (J*F)]
  rw [hd]
  refine norm_integral_le_of_norm_le ((hf.const_mul J).mul_const _) ?_
  filter_upwards with Q
  have hd' : J * ‖slotFrequency S C D Q‖ * (A*B*h^k) =
      ∫ X, Y.siteMass S X * ‖slotFrequency S C D Q‖ * (A*B*h^k) := by
    rw [integral_mul_const,integral_mul_const]
  rw [hd']
  refine norm_integral_le_of_norm_le ((hj.mul_const _).mul_const _) ?_
  filter_upwards with X
  have hx := Y.siteMass_nonneg S X
  by_cases ho : Y.imageOuter C D K h S w i (G h s) X Q = 0
  · rw [ho,zero_mul,norm_zero]
    positivity
  rw [norm_mul]
  refine (mul_le_mul (h₁ s hs K X Q) (h₂ s hs X Q ho) (norm_nonneg _) (by positivity)).trans ?_
  rw [pow_add,mul_assoc (Y.siteMass S X * ‖slotFrequency S C D Q‖)]
  apply le_of_eq
  unfold n
  field_simp

end Polygon.Transfer.NormalForm.Sectors.Mesh

