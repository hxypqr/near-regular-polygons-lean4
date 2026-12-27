import Polygon.OrbitBandSpecialize
import Polygon.OrbitWordAngle

/-! # Removing the actual angular denominators

Only pairs used by the circuit are tested. Poles of unused pairs impose
no side conditions on analytic continuation.
-/
noncomputable section
namespace Polygon.Transfer
open Real Filter Topology Set
variable {n m : ℕ} {u : ℝ} {a b : ℝ → ℝ}

def coneDen (n : ℕ) (θ : ℝ) := cos (π^2 / wedge n) - cos (π*θ / wedge n)

lemma coneDen_analytic (n : ℕ) (h : AnalyticOnNhd ℝ a univ) :
    AnalyticOnNhd ℝ (fun t => coneDen n (a t)) univ := by
  intro t ht
  unfold coneDen
  simp only [div_eq_mul_inv]
  have ha : AnalyticAt ℝ (fun s => π*a s*(wedge n)⁻¹) t :=
    (analyticAt_const.mul (h t ht)).mul analyticAt_const
  exact analyticAt_const.sub (Real.analyticAt_cos.comp ha)

theorem ClearAt.cone_weight (hn : 5 ≤ n) (h : AnalyticOnNhd ℝ a univ)
    (hu : coneDen n (a u) ≠ 0) :
    ClearAt u (fun t (_ : Unit) => cone n (a t)) := by
  let q := fun t => 2*wedge n*coneDen n (a t)
  have hq : AnalyticOnNhd ℝ q univ := analyticOnNhd_const.mul (coneDen_analytic n h)
  have h0 : q u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (wedge_pos hn).ne') hu
  have hh := (const (u := u) (fun _ : Unit => sin (π^2 / wedge n))).mul (inv hq h0)
  simp only [← div_eq_mul_inv] at hh
  exact hh

def SafeJoint (n : ℕ) (x y : ℝ) :=
  coneDen n (x-y) ≠ 0 ∧ coneDen n (x+y) ≠ 0

theorem StrictJoint.safe {x y : ℝ} (h : StrictJoint n x y) : SafeJoint n x y :=
  ⟨sub_ne_zero.mpr h.same, sub_ne_zero.mpr h.opposite⟩

theorem ClearAt.diffraction_weight (hn : 5 ≤ n) (ha : AnalyticOnNhd ℝ a univ)
    (hb : AnalyticOnNhd ℝ b univ) (hu : SafeJoint n (a u) (b u)) :
    ClearAt u (fun t (_ : Unit) => diffraction n (a t) (b t)) :=
  (cone_weight hn (ha.sub hb) hu.1).sub (cone_weight hn (ha.add hb) hu.2)

namespace Shear

def Separate (m : ℕ) (x : (ℕ → ℝ) → ℝ) :=
  ∀ k < m, ∀ p, AnalyticOnNhd ℝ (fun t => x (Function.update p k t)) univ

variable {x y : (ℕ → ℝ) → ℝ}

theorem Separate.coord (i m : ℕ) : Separate m (fun p => p i) := by
  intro k _ p
  by_cases hi : i = k
  · subst i
    simpa using (analyticOnNhd_id : AnalyticOnNhd ℝ (fun t : ℝ => t) univ)
  · simp only [Function.update_of_ne hi]
    exact analyticOnNhd_const

theorem Separate.safe (n : ℕ) (h : Separate m x) (g : Separate m y) :
    Avoids (fun p => SafeJoint n (x p) (y p)) m := by
  have hm := Avoids.nonzero (m := m) (q := fun p => coneDen n (x p-y p))
    (fun k hk p => coneDen_analytic n ((h k hk p).sub (g k hk p)))
  have hp := Avoids.nonzero (m := m) (q := fun p => coneDen n (x p+y p))
    (fun k hk p => coneDen_analytic n ((h k hk p).add (g k hk p)))
  intro k hk p h0
  exact (hm k hk p h0.1).and (hp k hk p h0.2)

end Shear
end Polygon.Transfer
