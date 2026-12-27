import Polygon.OrbitHexWaveSommerfeldMaskJets

/-! Bounds after transfer to the unit packet. No derivative of a hard
support projection occurs, even in the complement term. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff
open Shear.Billiard.Angular

private lemma vanished (k : ℕ) (f g : Plane → ℂ) {x : Plane} (hx : x ∉ tsupport f) :
    iteratedFDeriv ℝ k (fun p => f p * g p) x = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => hx (closure_mono ?_
    (tsupport_iteratedFDeriv_subset k h))
  intro y hy
  change f y * g y ≠ 0 at hy
  exact left_ne_zero_of_mul hy

theorem Shielded.slot_jets (H : Y.Shielded Z S w i) (D : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
    ∀ B a : ℝ, ∀ u : FilterMask, Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B a D u →
    a ∈ Ioc (0:ℝ) 1 →
    (Y.A.supports (w (previous i))).Nonempty → (Y.A.supports (w i)).Nonempty →
    ∀ j ∈ ({w (previous i),w i} : Set (Fin Y.A.count)), ∀ p ∈ interior K.pts,
      ‖iteratedFDeriv ℝ k (fun q => (Y.A.m j).f q * u.f q) p‖ ≤ C*(a⁻¹)^k ∧
      ‖iteratedFDeriv ℝ k (outsideWeight (Y.A.m j) u) p‖ ≤ C*(a⁻¹)^k := by
  obtain ⟨r,R,hr,hv⟩ := H.annular
  obtain ⟨C,hC,hc⟩ := Y.fine.smooth.gate_jets hr R D k
  refine ⟨C,hC,?_⟩
  filter_upwards [hv] with z hz
  intro K G B a u hu ha h₁ h₂ j hj p hp
  by_cases hs : p ∈ Y.A.supports j
  · have hr' : dist p (point (Y.A.edge (w i)+1) z) ∈ Icc r R := by
      rcases hj with rfl | rfl
      · exact hz p hs _ h₂.choose_spec p (by simp)
      exact hz _ h₁.choose_spec p hs p (by simp)
    exact hc G hu ha p hp hr'.1 hr'.2 j
  unfold outsideWeight
  rw [vanished k _ u.f hs,vanished k _ (fun p => 1-u.f p) hs,norm_zero]
  have := ha.1
  exact ⟨by positivity,by positivity⟩

theorem Shielded.packet_gates (H : Y.Shielded Z S w i) (D : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
    ∀ (B : ℝ) (m : ℕ) (h : ℝ) (u : FilterMask),
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) D u →
    h ∈ Ioc (0:ℝ) 1 →
    (Y.A.supports (w (previous i))).Nonempty → (Y.A.supports (w i)).Nonempty →
    ∀ j ∈ ({w (previous i),w i} : Set (Fin Y.A.count)), ∀ c y : Plane,
    c + √h • y ∈ interior K.pts →
      ‖iteratedFDeriv ℝ k (fun p => (Y.A.m j).f (c+√h • p) * u.f (c+√h • p)) y‖ ≤
        C * h^((k:ℝ)/(4*((m:ℝ)+1))) ∧
      ‖iteratedFDeriv ℝ k (fun p => outsideWeight (Y.A.m j) u (c+√h • p)) y‖ ≤
        C * h^((k:ℝ)/(4*((m:ℝ)+1))) := by
  obtain ⟨C,hC,hc⟩ := H.slot_jets D k
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with z hz
  intro K G B m h u hu hh h₁ h₂ j hj c y hy
  have hα : 0 ≤ angleExponent m := by
    unfold angleExponent
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have ha : h ^ angleExponent m ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hh.1 _,Real.rpow_le_one hh.1.le hh.2 hα⟩
  obtain ⟨hp,hq⟩ := hz G B _ u hu ha h₁ h₂ j hj _ hy
  have hs := sqrt_pos.mpr hh.1
  rw [norm_rescale hs (fun q => (Y.A.m j).f q * u.f q) c y k,
    norm_rescale hs (outsideWeight (Y.A.m j) u) c y k,←packet_power hh.1 m k,
    mul_left_comm C]
  exact ⟨mul_le_mul_of_nonneg_left hp (by positivity),
    mul_le_mul_of_nonneg_left hq (by positivity)⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh

