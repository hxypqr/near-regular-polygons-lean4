import Polygon.OrbitWordParamConeMatchedArc
import Polygon.OrbitWordParamConeMatchedJet

/-! # Angular principal term for the product of actual compact wave tests -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors Slab
variable {n m : ℕ} [NeZero n] {D : Circuit n (m+1)} {R : Body}
variable {C : Cutoff} {x : space n} {s : Arms m} {Y : Plan D C x} {L : ℝ}

theorem Plan.Matched.principal (H : Y.Matched) (hn : 5 ≤ n)
    (hR : Regular n R) (hd : inward D) (hs : Y.supports s)
    (hc : Away C) (hL : totalLength D.legs 0 = L) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (W : Fin (m+1) → Slab.Local) (b : V m → ℂ),
      (∀ i, duration D s i - ρ < (W i).W.lo ∧ (W i).W.hi < duration D s i + ρ) ∧
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ᶠ u in 𝓝 0, b u = 1) ∧
      ∀ A B E : ℝ, ∃ M : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
        ∀ p : ℝ, C.band.weight p ≠ 0 → ∀ F : Anchored D (h • t • x) s p,
        ∀ a : V m → ℂ, a 0 = 1 → IntegrableOn a (F.g '' F.U) →
        (∫ u in F.g '' F.U, ‖a u‖) ≤ E → (∀ u, a u ≠ 0 → b u ≠ 0) →
        Y.Smooth (h:=h) (t:=t) (s:=s) (p:=p) F a A B →
        ‖C.chi (m+1) p • actualIntegral D W (h • t • x) F a h -
          leadingDensity D C h (flightShift D L h (t • x)) p‖ ≤
          |C.chi (m+1) p| * (M * h^(((m:ℝ)+1)/2-1/2)) := by
  obtain ⟨W,b,hW,hb,hk,hb₀,he⟩ := H.arc hn hR hd hs hc hρ
  refine ⟨W,b,hW,hb,hk,hb₀,fun A B E => ?_⟩
  obtain ⟨K,hK,hk⟩ := he m
  obtain ⟨Q,hq⟩ := Y.jet_bound (by omega) hc hL A B
  refine ⟨max E 0*K + Q,?_⟩
  filter_upwards [hk,hq,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h hf hg hh hu t ht p hp F a ha hi he hm hj
  change 0 < h at hh
  have hr : h^m ≤ h^(((m:ℝ)+1)/2-1/2) := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh hu.le (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have hj' := hg t ht p hp s hs F a ha hj
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (C.chi (m+1) p • siteIntegral D (h • t • x) Y.P.gates F a h) _).trans ?_
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,add_mul,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hj'
  refine (hf t ht p hp F a hi hm).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (he.trans (le_max_left ..)) (mul_le_mul_of_nonneg_left hr hK)
    (by positivity) (le_max_right ..)


end Polygon.Transfer.NormalForm.Cone
