import Polygon.OrbitHexWaveSommerfeldImageOuter
import Polygon.OrbitHexWaveSommerfeldImageIntegrable

/-! An integrable envelope for the remaining factors after deleting
the two incident pulses of one reflected word. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} (Y : Mesh P) {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    (i : Fin (S.degree+1))

def BoundedPulses {n : ℕ} {T : Window.Schedule n} (G : ℝ → ℝ → Pulse T) :=
  ∀ j, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
    ∀ (u v : Plane) (q : ℝ), ‖G h s j u v q‖ ≤ M*(1+|q/h|)

def MeasurablePulses {n : ℕ} {T : Window.Schedule n} (G : ℝ → ℝ → Pulse T) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ j,
    Measurable (fun z : (Plane × Plane) × ℝ => G h s j z.1.1 z.1.2 z.2)

variable {G : ℝ → ℝ → Pulse S}

theorem image_admissible (C D : Cutoff) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {G : ℝ → ℝ → Pulse S} (hm : MeasurablePulses G) (hb : BoundedPulses G) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ K : Body,
      Integrable (Y.imageField C D K h S w (G h s)) := by
  choose M hM hG using hb
  filter_upwards [hm,eventually_all.mpr hG] with h hu hv s hs K
  exact Y.image_integrable C D K h S w _ (hu s hs)
    (fun j => ⟨M j,hM j,hv j s hs⟩)

lemma residue_bound (hb : BoundedPulses G) {b : ℝ} (hu : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∀ (X : Fin S.degree → Plane) (Q : Fin (S.degree+1) → ℝ), (∀ j, |Q j| ≤ b) →
      ‖residue S i (G h s) X Q‖ ≤ B / h^(S.degree+1) := by
  choose m hm he using hb
  let J := (Finset.univ.erase i).erase (i+1)
  let c (j) := m j * (1+b)
  have hn := Finset.prod_nonneg (s:=J) (f:=c) (fun j _ => mul_nonneg (hm j) (by positivity))
  refine ⟨∏ j ∈ J, c j,hn,?_⟩
  filter_upwards [eventually_all.mpr he,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h ho hh hh' s hs X Q hQ
  change 0 < h at hh
  have H (j) (x y : Plane) : ‖G h s j x y (Q j)‖ ≤ c j / h := by
    refine (ho j s hs x y (Q j)).trans ?_
    unfold c
    rw [mul_div_assoc,abs_div,abs_of_pos hh]
    refine mul_le_mul_of_nonneg_left ?_ (hm j)
    exact (show 1+|Q j|/h = (h+|Q j|)/h from by rw [add_div,div_self hh.ne']).le.trans
      (div_le_div_of_nonneg_right (add_le_add hh'.le (hQ j)) hh.le)
  rw [residue,norm_prod]
  refine (Finset.prod_le_prod (s:=J) (fun j _ => norm_nonneg _)
    (fun j _ => H j (splice i X 0 (previous j)) (splice i X 0 j))).trans ?_
  have hj : J.card ≤ S.degree+1 := by simpa using Finset.card_le_univ J
  rw [Finset.prod_div_distrib,Finset.prod_const]
  exact div_le_div_of_nonneg_left hn (pow_pos hh _) (pow_le_pow_of_le_one hh.le hh'.le hj)

lemma image_control (H : Surrounds D C) (hb : BoundedPulses G) (w : Y.SlotWord S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∀ (K : Body) (X : Fin S.degree → Plane) (Q : Fin (S.degree+1) → ℝ),
      ‖Y.imageOuter C D K h S w i (G h s) X Q‖ ≤
        Y.siteMass S X * ‖slotFrequency S C D Q‖ * (B/h^(2*(S.degree+1))) := by
  obtain ⟨a,b,ha,hab,hf⟩ := bandpass_interval H
  obtain ⟨B,hB,hu⟩ := residue_bound i hb (ha.trans_le hab)
  refine ⟨B,hB,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with h hR hh s hs K X Q
  change 0 < h at hh
  have hn := Y.siteMass_nonneg S X
  by_cases ho : Y.imageOuter C D K h S w i (G h s) X Q = 0
  · rw [ho,norm_zero]
    positivity
  have hQ (j) : |Q j| ≤ b := by
    have hp := hf _ _ ((Y.image_support ho).2 j)
    rw [abs_of_pos (ha.trans_le hp.1)]
    exact hp.2
  have he : ‖((↑(2*π*h):ℂ)⁻¹)^(S.degree+1)‖ ≤ 1 / h^(S.degree+1) := by
    rw [norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,← one_div]
    exact one_div_le_one_div_of_le (pow_pos hh _) (pow_le_pow_left₀ hh.le
      (le_mul_of_one_le_left hh.le (by linarith [pi_gt_three])) _)
  rw [imageOuter,norm_mul,norm_mul,norm_mul,mul_assoc _ ‖((↑(2*π*h):ℂ)⁻¹)^(S.degree+1)‖]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (Y.outer_masks_le S w i X K) (norm_nonneg _))
    ?_ (by positivity) (by positivity)
  refine (mul_le_mul he (hR s hs X Q hQ) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_div_comm,one_mul,two_mul,← pow_add]

end Polygon.Transfer.NormalForm.Sectors.Mesh

