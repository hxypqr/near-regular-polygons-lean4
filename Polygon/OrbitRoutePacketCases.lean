import Polygon.OrbitRouteLiftedPhases

/-! # A single alternative for the entire packet and frequency band

The retained branch fixes one trajectory, independent of the point of
integration and of the frequency in the bracket. On the rejected
branch the gradient lower bound grows linearly with momentum. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Set Real OrbitMark Transfer.Ray Metric Hexagon.Packet.Spectral
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p x ξ : Plane} {i : Fin n} {r a B t κ b d h : ℝ}
    {u : FilterMask} {D : ℕ → ℝ} {U : Set Plane}

def BandCases (z : space n) (K : Body) (i : Fin n) (r a t h : ℝ)
    (u : FilterMask) (U : Set Plane) :=
  ∀ b d : ℝ, 0 < b → b ≤ d → ∀ x ξ : Plane,
    (∀ p ∈ U, p ∈ K.pts → u.f p ≠ 1 → dist p x ≤ √h →
      ∀ κ ∈ Icc b d, b*a*(1+‖ξ‖)/(129*(1+d)) ≤
        ‖fderiv ℝ (phase x ξ (point (i+1) z) (-κ)) p‖) ∨
    (b/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*d ∧ Transport z K (r/2) a t x ξ)

lemma gradient_cost {g : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : 0 < b)
    (hk : κ ∈ Icc b d) (hg : κ*a/128 < g) (hv : ‖ξ‖ - κ ≤ g) :
    b*a*(1+‖ξ‖)/(129*(1+d)) ≤ g := by
  have hk' := hb.trans_le hk.1
  have hd := hk'.trans_le hk.2
  have hp := ha.1
  have hg' : 0 ≤ g := (by positivity : 0 < κ*a/128).le.trans hg.le
  rw [div_le_iff₀ (by positivity)]
  have h₁ : 1+‖ξ‖ ≤ 1+d+g := by linarith [hk.2]
  have h₂ : b*a ≤ 128*g := by linarith [mul_le_mul_of_nonneg_right hk.1 hp.le]
  have h₃ : b*a ≤ 1+d :=
    (mul_le_of_le_one_right hb.le ha.2).trans ((hk.1.trans hk.2).trans (le_add_of_nonneg_left zero_le_one))
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ b*a)).trans ?_
  rw [mul_add]
  linarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 1+d),
    mul_le_mul_of_nonneg_right h₃ hg']

theorem Screen.band_cases (hu : Screen z i B a D u) (H : NearTable z K)
    (ht : t ∈ Icc 0 B) (hr : 0 < r) (ha : a ∈ Ioc (0:ℝ) 1)
    (hU : ∀ p ∈ U, r ≤ dist p (point (i+1) z)) (hh : √h ≤ min r 1*a/512) :
    BandCases z K i r a t h u U := by
  intro b d hb hbd x ξ
  by_cases h : b/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*d ∧ Transport z K (r/2) a t x ξ
  · exact .inr h
  left
  intro p hp hpk hpu hx κ hk
  have hd := hU p hp
  have hn := dist_pos.mp (hr.trans_le hd)
  have hk' := hb.trans_le hk.1
  apply gradient_cost ha hb hk
  · rcases hu.lifted H ht hr ha hpk hd hpu (hx.trans hh) ξ hk' with he|he
    · exact he.1
    have he' : 2*d < ‖ξ‖ := lt_of_not_ge fun h' => h
      ⟨by linarith [hk.1,he.1],h',he.2⟩
    have hv := norm_sub_norm_le ξ (κ • unitDir (p-point (i+1) z))
    rw [phase_norm hn,neg_smul,←sub_eq_add_neg]
    rw [norm_smul,unit_norm (sub_ne_zero.mpr hn),Real.norm_of_nonneg hk'.le,mul_one] at hv
    linarith [mul_le_of_le_one_right hk'.le ha.2,hk.2]
  rw [phase_norm hn,neg_smul,←sub_eq_add_neg]
  have hv := norm_sub_norm_le ξ (κ • unitDir (p-point (i+1) z))
  rwa [norm_smul,unit_norm (sub_ne_zero.mpr hn),Real.norm_of_nonneg hk'.le,mul_one] at hv

end Polygon.Transfer.Shear.Billiard.Angular
