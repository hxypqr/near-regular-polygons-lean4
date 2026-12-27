import Polygon.OrbitSquareSecond

/-! Symmetry selection rules for the direct energy term on the physical square. -/

noncomputable section
namespace Polygon.Square.Sine
open Real MeasureTheory Set
attribute [local fun_prop] wave_cont

lemma slope_orthogonal {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) :
    (∫ x in Icc (0:ℝ) 1, slope m x * slope n x) = 0 := by
  have h := integral_boundary (g := fun x => wave m x * slope n x)
    (f := fun x => slope m x * slope n x + (-(freq n)^2) * (wave m x * wave n x))
    (by fun_prop) (fun x => by
      convert (wave_deriv m x).mul (slope_deriv n x) using 1 <;> try rfl
      ring)
  rw [integral_pair (f := fun x => slope m x * slope n x)
    (g := fun x => (-(freq n)^2) * (wave m x * wave n x)) (by fun_prop) (by fun_prop),
    integral_const_mul,orthogonal_Icc hm hn,if_neg hne,wave_zero,wave_one] at h
  simpa using h

end Polygon.Square.Sine

namespace Polygon.Square.Domain
open Tail.Physical MeasureTheory Set Real Sine
attribute [local fun_prop] Sine.wave_cont
variable {R : Body} {m n : ℕ}

lemma direct_comm (u v : ℝ) (F G : H R) : direct u v F G = direct u v G F := by
  apply integral_congr_ae
  filter_upwards with p
  rw [mul_comm (u*dx F p + v*dy F p)]

lemma direct_exchange (hR : Regular 4 R) (m n i j : ℕ) :
    direct 0 1 (mode hR m n) (mode hR i j) = direct 1 0 (mode hR n m) (mode hR j i) := by
  have hs := exchange_restricted hR
  simp only [direct,zero_mul,one_mul,add_zero,zero_add]
  rw [← hs.integral_comp' (fun p => weight p * (dx (mode hR n m) p * dx (mode hR j i) p))]
  apply integral_congr_ae
  filter_upwards [mode_dy hR m n, mode_dy hR i j,hs.quasiMeasurePreserving.ae (mode_dx hR n m),
    hs.quasiMeasurePreserving.ae (mode_dx hR j i)] with p ha hb hc hd
  rw [ha,hb,hc,hd,weight,weight,X_exchange,Y_exchange]
  ring

lemma direct_vanish (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) :
    direct 1 0 (mode hR m n) (mode hR n m) = 0 := by
  have hs := (weighted_pair hR (f := fun p => dx (mode hR m n) p * dx (mode hR n m) p)
    (fun x => Sine.slope m x * Sine.slope n x) (fun y => Sine.wave n y * Sine.wave m y) (by
      filter_upwards [mode_dx hR m n, mode_dx hR n m] with p ha hb
      rw [ha,hb]
      unfold Sine.slope Sine.wave freq
      ring)).2
  simp only [direct,one_mul,zero_mul,add_zero]
  rw [hs,orthogonal_Icc hn hm, if_neg hne.symm, slope_orthogonal hm hn hne]
  ring

lemma mixed_diag_zero (hR : Regular 4 R) (m n : ℕ) :
    mixed (mode hR m n) (mode hR m n) = 0 := by
  have hs := (weighted_pair hR (f := fun p => dx (mode hR m n) p * dy (mode hR m n) p)
    (fun x => Sine.slope m x * Sine.wave m x) (fun y => Sine.slope n y * Sine.wave n y) (by
      filter_upwards [mode_dx hR m n, mode_dy hR m n] with p ha hb
      rw [ha,hb]
      unfold Sine.slope Sine.wave freq
      ring)).2
  change _ = 16 * (xxsc m m * sc n n + sc m m * xxsc n n) at hs
  have he (p : Plane) :
      weight p * (dx (mode hR m n) p * dy (mode hR m n) p +
        dy (mode hR m n) p * dx (mode hR m n) p) =
        2 * (weight p * (dx (mode hR m n) p * dy (mode hR m n) p)) := by ring
  simp_rw [mixed,he]
  rw [integral_const_mul,hs,sc_diag,sc_diag]
  ring

lemma mixed_even_zero (hR : Regular 4 R) (he : Even (m+n)) :
    mixed (mode hR m n) (mode hR n m) = 0 := by
  rw [Nat.even_iff] at he
  have h : n%2 = m%2 := by omega
  rw [mixed_moments hR, sc_same h, sc_same h.symm]
  ring

end Polygon.Square.Domain
