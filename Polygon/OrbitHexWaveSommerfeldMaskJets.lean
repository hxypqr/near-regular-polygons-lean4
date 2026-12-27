import Polygon.OrbitHexWaveSommerfeldMaskAction

/-! Uniform spatial bounds for the smooth rejection multiplier. The
bounds hold up to either side from the polygon interior. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Hexagon.Packet Hexagon.Packet.Spectral
open Annulus Shear.Billiard.Angular CutOrder
open scoped ContDiff InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N] {A : Layout N} {z : space N} {e : Fin N}
    {B a : ℝ} {D : ℕ → ℝ} {u : FilterMask} {K : Body}

omit [NeZero N] in
lemma Layout.Smooth.gate_bound (hs : A.Smooth) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, ‖iteratedFDeriv ℝ l (A.m j).f x‖ ≤ C := by
  choose C hc using fun j =>
    ((hs.support j).iteratedFDeriv l).exists_bound_of_continuous
      ((hs.smooth j).continuous_iteratedFDeriv (m:=l) (WithTop.coe_le_coe.mpr (le_top : (l:ℕ∞) ≤ ⊤)))
  refine ⟨∑ j, |C j|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),fun j x => ?_⟩
  exact (hc j x).trans ((le_abs_self _).trans (Finset.single_le_sum
    (f:=fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))

lemma Layout.Smooth.outsideWeight_smooth (hs : A.Smooth) (H : Shear.Billiard.Angular.Screen z e B a D u)
    (G : Tail.Fan.NormalData K z) (j : Fin A.count) :
    ContDiffOn ℝ ∞ (outsideWeight (A.m j) u) (interior K.pts) := by
  refine (hs.smooth j).contDiffOn.mul (contDiffOn_const.sub ?_)
  intro x hx
  exact (H.smooth (G.gap e) ((in_sector G e x).mp
    (interior_mono (body_sector G e) hx))).contDiffWithinAt

private lemma product_jets (f g : Plane → ℂ) (k : ℕ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiffOn ℝ ∞ g (interior K.pts))
    {x : Plane} (hx : x ∈ interior K.pts) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (k-i) g x‖ := by
  have he (φ : Plane → ℂ) (l : ℕ) :
      iteratedFDerivWithin ℝ l φ (interior K.pts) x = iteratedFDeriv ℝ l φ x :=
    iteratedFDerivWithin_of_isOpen l isOpen_interior hx
  simpa only [he] using norm_iteratedFDerivWithin_mul_le hf.contDiffOn hg
    isOpen_interior.uniqueDiffOn hx (n:=k) (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤))

theorem Layout.Smooth.gate_jets (hs : A.Smooth) {r : ℝ} (hr : 0 < r) (R : ℝ)
    (D : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Body} {z : space N}, Tail.Fan.NormalData K z →
    ∀ {e : Fin N} {B a : ℝ} {u : FilterMask},
    Shear.Billiard.Angular.Screen z e B a D u → a ∈ Ioc (0:ℝ) 1 →
    ∀ x ∈ interior K.pts, r ≤ dist x (point (e+1) z) → dist x (point (e+1) z) ≤ R →
    ∀ j : Fin A.count,
      ‖iteratedFDeriv ℝ k (fun p => (A.m j).f p * u.f p) x‖ ≤ C * (a⁻¹)^k ∧
      ‖iteratedFDeriv ℝ k (outsideWeight (A.m j) u) x‖ ≤ C * (a⁻¹)^k := by
  choose F hF hf using hs.gate_bound
  choose W hW hw using Shear.Billiard.Angular.Screen.jets (n:=N) hr R D
  refine ⟨∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * F i * W (k-i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hF i)) (hW _)),?_⟩
  intro K z G e B a u H ha x hx h₀ h₁ j
  have hu : ContDiffOn ℝ ∞ u.f (interior K.pts) := fun y hy =>
    (H.smooth (G.gap e) ((in_sector G e y).mp
      (interior_mono (body_sector G e) hy))).contDiffWithinAt
  have hq (l : ℕ) := hw l z e B a u H ha x _ (G.gap e)
    ((in_sector G e x).mp (interior_mono (body_sector G e) hx)) h₀ h₁
  rw [Finset.sum_mul]
  have hb (g : Plane → ℂ) (hg : ContDiffOn ℝ ∞ g (interior K.pts))
      (hc : ∀ l, ‖iteratedFDeriv ℝ l g x‖ ≤ W l * (a⁻¹)^l) :
      ‖iteratedFDeriv ℝ k (fun p => (A.m j).f p * g p) x‖ ≤
      ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * F i * W (k-i) * (a⁻¹)^k := by
    refine (product_jets _ _ k (hs.smooth j) hg hx).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [mul_assoc _ (W _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf i j x) (by positivity))
      ((hc _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_inv₀ ha.1 |>.mpr ha.2) (Nat.sub_le k i)) (hW _)))
      (norm_nonneg _) (mul_nonneg (by positivity) (hF _))
  exact ⟨hb u.f hu (fun l => (hq l).1),
    hb (fun p => 1-u.f p) (contDiffOn_const.sub hu) (fun l => (hq l).2)⟩

end Polygon.Transfer.NormalForm.Sectors

