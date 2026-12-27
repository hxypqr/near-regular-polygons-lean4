import Polygon.OrbitAxisMixed

/-! # Assembly on the common position and frequency plane

A finite family of translated local masks is tested by a pointwise
partition on each reference circuit. Integration recovers exactly the
registered physical word, including all order-equal and higher sheets. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology Longitudinal CutOrder CornerPlan MeasureTheory
open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


open scoped Fin.CommRing
variable {n r j q : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {B : CircuitFamily n r j} {C D : Cutoff} {x : space n} {s : ℝ}
    {P : Subdivision hn hR B.L} {Y : Mesh P} {Z : Slab}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)} {ℓ : ℝ}

theorem translated_channels (i : Fin q → Fin j) (τ : Fin q → ℝ)
    (m : Fin q → ℝ × ℝ → ℝ) (g : Fin j → ℝ → ℝ)
    (h₁ : ∀ u, Continuous (m u)) (h₂ : ∀ u, HasCompactSupport (m u))
    (hp : ∀ a, ∀ᵐ v : ℝ × ℝ, C.band.weight v.2 ≠ 0 →
      (∑ u, if i u = a then m u (v.1 - τ u,v.2) else 0) = g a v.1) :
    (∑ u, ∫ v, m u v • channelAt B C x s (i u) v.2) =
      ∑ a, (∫ t, g a t) • (CircuitFamily.scalar r 1 * (B.W a •
        Hexagon.Packet.profile C (B.first a (s • x)))) := by
  let f (a : Fin j) (u : Fin q) (v : ℝ × ℝ) :=
    m u v • channelAt B C x s a v.2
  have hf (a u) : Integrable (f a u) := by
    have h := (continuous_channelAt B C x s a).comp (continuous_snd (X:=ℝ))
    exact ((h₁ u).smul h).integrable_of_hasCompactSupport ((h₂ u).smul_right)
  let W (a : Fin j) (u : Fin q) (v : ℝ × ℝ) :=
    if i u = a then f a u (v-(τ u,0)) else 0
  have hi (a u) : Integrable (W a u) := by
    by_cases hu : i u = a
    · simp only [W,if_pos hu]
      exact (hf a u).comp_sub_right _
    simp [W,hu]
  have he (a u) : (∫ v, W a u v) = if i u = a then ∫ v, f a u v else 0 := by
    by_cases hu : i u = a
    · simp only [W,if_pos hu,integral_sub_right_eq_self]
    simp [W,hu]
  calc
    _ = ∑ a, ∑ u, ∫ v, W a u v := by
      simp_rw [he]
      rw [Finset.sum_comm]
      simp [f]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [←integral_finsetSum _ (fun u _ => hi a u),←channelAt_integral B C x s a]
      apply integral_congr_ae
      filter_upwards [hp a] with v hv
      by_cases hz : C.band.weight v.2 = 0
      · simp [W,f,channelAt,hz]
      rw [←hv hz,Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro u _
      have hsub : v - (τ u,0) = (v.1 - τ u,v.2) := by ext <;> simp
      by_cases hu : i u = a <;> simp [W,f,hu,hsub]

theorem value_sum_of_partition
    (F : Mobile Y Z) (H : ∀ E, Isolated E → Synced E (T E)) (A : Origins B Y ℓ)
    (hc : Away C) (hd : Surrounds D (adjusted B hc))
    (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (T E))
    {U : ∀ c : Y.Center, c.Box} (V : Fin q → Y.Piece U x r)
    (i : Fin q → Fin j) (τ : Fin q → ℝ) (m : Fin q → ℝ × ℝ → ℝ)
    (h₁ : ∀ u, Continuous (m u)) (h₂ : ∀ u, HasCompactSupport (m u))
    (ho : ∀ u, (V u).c.order ≠ r → m u = 0)
    (hf : ∀ u, let c := (V u).c
      ∀ h : c.order = r, B.length (i u) = ArmRecord.phaseLength (label h) (c.join.arm h) ∧
      B.W (i u) = flux h (c.join.arm h) ∧
      (∀ v, m u v ≠ 0 → c.A.Spaced (fun _ => v.1)) ∧
      ∀ᵐ v : ℝ × ℝ, let y := c.F (Longitudinal.axis c.S.degree v)
        (V u).a (0,s) y = m u v • (slotFrequency c.S (adjusted B hc) D y.2 * c.join.product y))
    (hp : ∀ a, ∀ᵐ v : ℝ × ℝ, C.band.weight v.2 ≠ 0 →
      (∑ u, if i u = a then m u (v.1 - τ u,v.2) else 0) =
      (Icc 0 B.L).indicator (fun t => F.registered H ℓ 0 E w (A.X a t)) v.1) :
    ∑ u, (V u).value s = amount B F H A C x E w s := by
  have he (u) : (V u).value s = ∫ v, m u v • channelAt B C x s (i u) v.2 := by
    unfold Mesh.Piece.value
    split
    next h =>
      obtain ⟨hl,hw,hu,ha⟩ := hf u h
      exact (V u).c.lead_mixed _ h _ hl hw x s (V u).a (m u) hc hd hu ha
    next h => simp [ho u h]
  simp_rw [he]
  rw [translated_channels i τ m (fun a => (Icc 0 B.L).indicator
    (fun t => F.registered H ℓ 0 E w (A.X a t))) h₁ h₂ hp]
  simp only [integral_indicator measurableSet_Icc,amount]

end Polygon.Transfer.NormalForm.Sectors.Mobile
