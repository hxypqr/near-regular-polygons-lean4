import Polygon.OrbitRouteCenters

/-! # Quantitative angular avoidance in the moving chart

Angles on the circle are measured first by chordal distance. A ray
missing the finite list of angular centers also avoids every developed
tip after a small change of direction. The lower bound grows with
the traveled time. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Real Set OrbitMark

variable {r a s ρ t : ℝ} {u d v : Plane}

lemma rescale_dist (s : ℝ) (d u : Plane) :
    dist (s • d) (s • u) = |s| * dist d u := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,dist_eq_norm]

lemma radial_error (hs : 0 < s) (hd : ‖d‖ = 1) (hv : v ≠ 0) :
    s * dist d (unitDir v) ≤ 2 * dist (s • d) v := by
  have he := abs_norm_sub_norm_le (s • d) v
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,hd,mul_one,← dist_eq_norm] at he
  have hh : dist (s • unitDir v) v = |s - ‖v‖| := by
    calc
      _ = dist (s • unitDir v) (‖v‖ • unitDir v) := by rw [radial]
      _ = _ := by rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,unit_norm hv,mul_one]
  have ht := dist_triangle (s • d) v (s • unitDir v)
  rw [rescale_dist,abs_of_pos hs,dist_comm v,hh] at ht
  linarith

lemma radial_clearance (hr : 0 < r) (hs : r ≤ s) (ha : a ≤ 1)
    (hd : ‖d‖ = 1) (hh : r/2 ≤ ‖v‖ → a ≤ dist d (unitDir v)) :
    s*a/2 ≤ dist (s • d) v := by
  have hp : 0 < s := hr.trans_le hs
  by_cases hv : r/2 ≤ ‖v‖
  · have hn := norm_pos_iff.mp ((half_pos hr).trans_le hv)
    linarith [radial_error hp hd hn,mul_le_mul_of_nonneg_left (hh hv) hp.le]
  · have he := norm_sub_norm_le (s • d) v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hd,mul_one,← dist_eq_norm] at he
    linarith [mul_le_mul_of_nonneg_left ha hp.le]

lemma ray_clearance (hr : 0 < r) (hρ : r ≤ ρ) (ht : 0 ≤ t) (ha : a ≤ 1)
    (hd : ‖d‖ = 1) (hh : r/2 ≤ ‖v‖ → a ≤ dist d (unitDir v))
    (hu : dist d u ≤ a/4) :
    (ρ+t)*a/4 ≤ dist (ρ • d + t • u) v := by
  have hl := radial_clearance hr (hρ.trans (le_add_of_nonneg_right ht)) ha hd hh
  have he := dist_triangle ((ρ+t) • d) (ρ • d + t • u) v
  rw [add_smul,dist_add_left,rescale_dist,abs_of_nonneg ht] at he
  rw [add_smul] at hl
  have ha' : 0 ≤ a := by linarith [show 0 ≤ dist d u from dist_nonneg]
  linarith [mul_le_mul_of_nonneg_left hu ht,mul_nonneg (hr.le.trans hρ) ha']

variable {n : ℕ} [NeZero n] {x : space n} {i : Fin n} {B : ℝ}

def Avoids (x : space n) (i : Fin n) (B r a : ℝ) (d : Plane) : Prop :=
  ∀ c ∈ centers x i B r, a ≤ dist d c

theorem Avoids.clearance (h : Avoids x i B r a d) (hr : 0 < r)
    (hρ : r ≤ ρ) (ht : 0 ≤ t) (ha : a ≤ 1) (hd : ‖d‖ = 1)
    (hu : dist d u ≤ a/4) (hv : v ∈ tips x i B) :
    (ρ+t)*a/4 ≤ dist (ρ • d + t • u) v :=
  ray_clearance hr hρ ht ha hd (fun hv' => h _ ⟨v,⟨hv,hv'⟩,rfl⟩) hu

theorem Avoids.physical (h : Avoids x i B r a d) (hr : 0 < r)
    (hρ : r ≤ ρ) (ht : 0 ≤ t) (ha : a ≤ 1) (hd : ‖d‖ = 1)
    (hu : dist d u ≤ a/4) {K : Body} {p v y : Plane} {L : ℝ}
    {w z : List (Fin n)} (H : NearTable x K) (hw : TimedRun x K p v w L)
    (hl : L ≤ B) (hz : z.length ≤ w.length + 2)
    (hy : Path.iso x z y - point i x = ρ • d + t • u) (j : Fin n) :
    (ρ+t)*a/4 ≤ dist y (point j x) := by
  have hs := h.clearance hr hρ ht ha hd hu (run_tip H hw hl hz i j)
  rw [← hy,dist_sub_right,IsometryEquiv.dist_eq] at hs
  exact hs

end Polygon.Transfer.Shear.Billiard.Angular
