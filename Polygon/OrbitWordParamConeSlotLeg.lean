import Polygon.OrbitWordParamConeSlotBeam

/-! # Uniform physical and reflected estimates for a compact frequency band -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}

open Spectral MeasureTheory

namespace Beam
variable {a b h p : ℝ} {L M : Beam N}



lemma scale_cost {c u : ℝ} (hc : 0 ≤ c) (hh : h ∈ Ioc (0:ℝ) 1)
    (hp : |p| ≤ b) (hu : u ≤ c*(1+|p/h|)) : u ≤ c*(1+b)/h := by
  refine hu.trans ?_
  rw [abs_div,abs_of_pos hh.1,mul_div_assoc]
  have he : 1 + |p|/h ≤ (1+b)/h := by
    rw [add_div]
    exact add_le_add ((one_le_div hh.1).mpr hh.2) (div_le_div_of_nonneg_right hp hh.1.le)
  exact mul_le_mul_of_nonneg_left he hc

lemma scale_rapid {c u : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hp : a ≤ |p|) (hu : 0 ≤ u) (j : ℕ) (hb : |p/h|^j*u ≤ c) :
    u ≤ (c/a^j)*h^j := by
  rw [abs_div,abs_of_pos hh] at hb
  have hs := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hp hh.le) j) hu).trans hb
  rw [div_pow,div_mul_eq_mul_div,(div_le_iff₀ (by positivity : 0 < h^j))] at hs
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < a^j),mul_comm u]
  exact hs

lemma actual_bound (L : Beam N) (W : Slab) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : space N} {K : Body}, Tail.Fan.NormalData K z →
      Tail.Fan.delta z L.edge ≤ π/2 → ∀ x y : Plane, ∀ h ∈ Ioc (0:ℝ) 1, ∀ p : ℝ, |p| ≤ b →
      ∀ t : ℝ, ‖L.actual W z x y h p t‖ ≤ C/h := by
  obtain ⟨c,hc,he⟩ := W.universal (a:=π/2) (by positivity)
  refine ⟨c*(1+b),by positivity,fun {z K} G hv x y h hh p hp t => ?_⟩
  rw [actual_eq]
  exact scale_cost hc hh hp (he _ (G.gap _) (by linarith) _ _ _ _ _)

lemma pulse_bound (W : Slab) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Beam N) (l : Image) (z : space N) (x y : Plane),
      ∀ h ∈ Ioc (0:ℝ) 1, ∀ p : ℝ, |p| ≤ b → ∀ t : ℝ, ‖L.pulse l W z x y h p t‖ ≤ C/h := by
  obtain ⟨c,hc,he⟩ := W.planar_cost
  refine ⟨c*(1+b),by positivity,fun L l z x y h hh p hp t => ?_⟩
  exact scale_cost hc hh hp (he _ dist_nonneg _ _ _)

lemma model_bound (L : Beam N) (W : Slab) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : space N) (x y : Plane),
      ∀ h ∈ Ioc (0:ℝ) 1, ∀ p : ℝ, |p| ≤ b → ∀ t : ℝ, ‖L.model W z x y h p t‖ ≤ C/h := by
  obtain ⟨c,hc,he⟩ := pulse_bound (N:=N) W hb
  refine ⟨L.images.card*c,by positivity,fun z x y h hh p hp t => ?_⟩
  unfold model
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ => c/h) ?_).trans_eq ?_)
  · intro l _
    have h₁ : ‖sign l‖ = 1 := by unfold sign; split <;> simp
    rw [norm_mul,h₁,one_mul]
    exact he L l z x y h hh p hp t
  · rw [Finset.sum_const,nsmul_eq_mul,mul_div_assoc]

theorem approximation (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (ho : L.Ordinary) :
    ∃ ρ d : ℝ, 0 < ρ ∧ 0 < d ∧ ∀ W : Slab, L.time-ρ < W.lo → W.hi < L.time+ρ →
      ∀ a : ℝ, 0 < a → ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
      Tail.Fan.NormalData K z → ∀ x ∈ Metric.closedBall L.start d, x ∈ interior K.pts →
      ∀ y ∈ Metric.closedBall L.stop d, y ∈ interior K.pts → ∀ h : ℝ, 0 < h →
      ∀ p : ℝ, a ≤ |p| → ∀ t : ℝ,
        ‖L.actual W z x y h p t - L.model W z x y h p t‖ ≤ C*h^j := by
  obtain ⟨ρ,d,hρ,hd,he⟩ := planar_window (i:=L.edge) h₅ G ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  refine ⟨ρ,d,hρ,hd,fun W hl hr a ha j => ?_⟩
  obtain ⟨C,hC,hc⟩ := he W hl hr j
  refine ⟨C/a^j,by positivity,?_⟩
  filter_upwards [hc] with z hz
  intro K F x hx hx' y hy hy' h hh p hp t
  rw [actual_eq,model_eq]
  exact scale_rapid ha hh hp (norm_nonneg _) j (hz F _ hx hx' _ hy hy' _ _ _)

end Beam

end Polygon.Transfer.NormalForm.Sectors
