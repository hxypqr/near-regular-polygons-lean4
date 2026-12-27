import Polygon.OrbitPacketBridge

/-! # Uniform envelope derivatives for the moving masks

The differentiated multiplier is controlled by the global derivative
bounds on the even family. The radial bounds use only the larger,
fixed spatial supports. -/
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

set_option maxHeartbeats 900000 in
theorem Shielded.mobile_packet_gate (H : Y.Shielded Z S w i)
    (V : Mobile Y Z) (D : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
    ∀ (B : ℝ) (m : ℕ) (h : ℝ) (u : FilterMask),
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) D u →
    h ∈ Ioc (0:ℝ) 1 →
    (Y.A.supports (w (previous i))).Nonempty → (Y.A.supports (w i)).Nonempty →
    ∀ j ∈ ({w (previous i),w i} : Set (Fin Y.A.count)), ∀ c y : Plane,
    c + √h • y ∈ interior K.pts →
      ‖iteratedFDeriv ℝ k (fun p => outsideWeight (V.G.m z j) u (c+√h • p)) y‖ ≤ C := by
  obtain ⟨r,R,hr,hv⟩ := H.annular
  obtain ⟨F,hF,hf⟩ := V.G.gate_bound Y.fine.smooth
  choose W hW hw using Shear.Billiard.Angular.Screen.jets (n:=N) hr R D
  let M := ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * F i * W (k-i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) (hF i)) (hW _)
  refine ⟨M,hM,?_⟩
  filter_upwards [hv,hf,V.G.supported] with z hz hgate hsup
  intro K G B m h u hu hh h₁ h₂ j hj c y hy
  let p := c+√h • y
  let a := h^angleExponent m
  have hα : 0 ≤ angleExponent m := by
    unfold angleExponent
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have ha : a ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hh.1 _,Real.rpow_le_one hh.1.le hh.2 hα⟩
  rw [norm_rescale (Real.sqrt_pos.mpr hh.1) (outsideWeight (V.G.m z j) u) c y k]
  have hb : ‖iteratedFDeriv ℝ k (outsideWeight (V.G.m z j) u) p‖ ≤ M*(a⁻¹)^k := by
    by_cases hs : p ∈ Y.A.supports j
    case neg =>
      have he : iteratedFDeriv ℝ k (outsideWeight (V.G.m z j) u) p = 0 := by
        by_contra hn
        apply hs
        apply hsup j
        refine closure_mono ?_ (tsupport_iteratedFDeriv_subset k
          (subset_closure (show p ∈ Function.support
            (iteratedFDeriv ℝ k (outsideWeight (V.G.m z j) u)) from hn)))
        intro b hb
        exact left_ne_zero_of_mul hb
      rw [he,norm_zero]
      exact mul_nonneg hM (pow_nonneg (inv_nonneg.mpr ha.1.le) _)
    have hd : dist p (point (Y.A.edge (w i)+1) z) ∈ Icc r R := by
      rcases hj with rfl | rfl
      · exact hz p hs _ h₂.choose_spec p (by simp)
      exact hz _ h₁.choose_spec p hs p (by simp)
    have hq (l : ℕ) := (hw l z _ B a u hu ha p _ (G.gap _)
      ((in_sector G _ p).mp (interior_mono (body_sector G _) hy)) hd.1 hd.2).2
    have hg : ContDiffOn ℝ ∞ (fun x => 1-u.f x) (interior K.pts) := by
      refine contDiffOn_const.sub fun x hx => ?_
      exact (hu.smooth (G.gap _) ((in_sector G _ x).mp
        (interior_mono (body_sector G _) hx))).contDiffWithinAt
    have ht := norm_iteratedFDerivWithin_mul_le (V.G.smooth_mask z j).contDiffOn hg
      isOpen_interior.uniqueDiffOn (x:=p) hy (n:=k)
      (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤))
    have he (φ : Plane → ℂ) (l : ℕ) :
        iteratedFDerivWithin ℝ l φ (interior K.pts) p = iteratedFDeriv ℝ l φ p :=
      iteratedFDerivWithin_of_isOpen l isOpen_interior hy
    simp only [he] at ht
    unfold M
    rw [Finset.sum_mul]
    refine ht.trans (Finset.sum_le_sum ?_)
    intro l _
    rw [mul_assoc _ (W _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hgate l j p) (by positivity))
      ((hq _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_inv₀ ha.1 |>.mpr ha.2) (Nat.sub_le k l)) (hW _)))
      (norm_nonneg _) (mul_nonneg (by positivity) (hF _))
  refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ (√h)^k by positivity)).trans ?_
  rw [mul_left_comm,show a = h^angleExponent m from rfl,packet_power hh.1]
  exact mul_le_of_le_one_right hM (Real.rpow_le_one hh.1.le hh.2 (by positivity))

set_option maxHeartbeats 850000 in
theorem Shielded.mobile_envelope_jets (H : Y.Shielded Z S w i) (V : Mobile Y Z) (D : ℕ → ℝ) (k : ℕ)
    (F : Coherent.Profile) (hf : ContDiff ℝ ∞ F.g)
    (hg : Function.support F.g ⊆ Metric.ball 0 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
    ∀ (B : ℝ) (m : ℕ) (h : ℝ) (u : FilterMask),
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) D u →
    h ∈ Ioc (0:ℝ) 1 →
    (Y.A.supports (w (previous i))).Nonempty → (Y.A.supports (w i)).Nonempty →
    ∀ j ∈ ({w (previous i),w i} : Set (Fin Y.A.count)), ∀ c y : Plane,
    c + √h • y ∈ interior K.pts →
      ‖iteratedFDeriv ℝ k (F.envelope c h (V.G.m z j) u) y‖ ≤ M := by
  have hs : HasCompactSupport F.g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hg.trans Metric.ball_subset_closedBall)
  choose A ha using fun l : ℕ =>
    (hs.iteratedFDeriv l).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (m:=l) (WithTop.coe_le_coe.mpr (le_top : (l:ℕ∞) ≤ ⊤)))
  have hA (l : ℕ) : 0 ≤ A l := (norm_nonneg _).trans (ha l 0)
  choose C hC hc using H.mobile_packet_gate V D
  refine ⟨∑ l ∈ Finset.range (k+1), (k.choose l:ℝ) * A l * C (k-l),
    Finset.sum_nonneg (fun l _ => mul_nonneg (mul_nonneg (by positivity) (hA l)) (hC _)),?_⟩
  filter_upwards [eventually_all.mpr (fun l : Fin (k+1) => hc l.val),V.G.smooth_layout Y.fine.smooth] with z hz hsm
  intro K G B m h u hu hh h₁ h₂ j hj c y hy
  let U : Set Plane := {p | c+√h • p ∈ interior K.pts}
  let w₀ := fun p : Plane => outsideWeight (V.G.m z j) u (c+√h • p)
  have ho : IsOpen U := isOpen_interior.preimage
    (by fun_prop : Continuous (fun p : Plane => c+√h • p))
  have hw : ContDiffOn ℝ ∞ w₀ U :=
    (hsm.outsideWeight_smooth hu G j).comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : Plane => c+√h • p)).contDiffOn (fun _ hp => hp)
  have he (φ : Plane → ℂ) (l : ℕ) :
      iteratedFDerivWithin ℝ l φ U y = iteratedFDeriv ℝ l φ y :=
    iteratedFDerivWithin_of_isOpen l ho hy
  have ht := norm_iteratedFDerivWithin_mul_le hf.contDiffOn hw ho.uniqueDiffOn
    (x:=y) hy (n:=k) (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤))
  simp only [he] at ht
  refine ht.trans (Finset.sum_le_sum ?_)
  intro l _
  have hb := hz ⟨k-l,by omega⟩ G B m h u hu hh h₁ h₂ j hj c y hy
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha l y) (by positivity))
    hb (norm_nonneg _)
    (mul_nonneg (by positivity) (hA l))

end Polygon.Transfer.NormalForm.Sectors.Mesh
