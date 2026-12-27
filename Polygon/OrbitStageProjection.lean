import Polygon.OrbitStageStable

/-! # The comparison inequality for two timed observations

In developed coordinates the component of the displacement along the
reference ray cannot increase. Equality on a direct link preserves the
norm of the displacement, and equality at a tip makes it radial. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Shear.Billiard.Angular
open scoped Fin.CommRing
namespace Comparison
variable {p q x y u v : Plane} {a b : ℝ}

lemma test (h : ‖u‖ = 1) (v : Plane) : inner ℝ u v ≤ ‖v‖ := by
  simpa only [h,one_mul] using real_inner_le_norm u v

lemma equality (h : ‖u‖ = 1) (he : inner ℝ u v = ‖v‖) : v = ‖v‖ • u := by
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,
    real_inner_smul_right,real_inner_comm,he,norm_smul,h,Real.norm_of_nonneg (norm_nonneg _)]
  ring

lemma unit (hv : v ≠ 0) : inner ℝ (unitDir v) v = ‖v‖ := by
  have hh := unit_norm hv
  calc
    _ = inner ℝ (unitDir v) (‖v‖ • unitDir v) := by rw [Angular.radial]
    _ = _ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hh]; ring

lemma direct (h : q ≠ p) (ht : dist y x = dist q p)
    (ha : a = inner ℝ (unitDir (q-p)) (x-p))
    (hb : b = inner ℝ (unitDir (q-p)) (y-q)) :
    b ≤ a ∧ (b = a → dist y q = dist x p) := by
  have hv := sub_ne_zero.mpr h
  have he : inner ℝ (unitDir (q-p)) (y-x) = b - a + ‖q-p‖ := by
    rw [show y-x = y-q - (x-p) + (q-p) by abel,inner_add_right,inner_sub_right,←ha,←hb,unit hv]
  rw [dist_eq_norm,dist_eq_norm] at ht
  have hh := unit_norm hv
  refine ⟨by linarith [test hh (y-x)],?_⟩
  intro hg
  have ht' := equality hh (show inner ℝ (unitDir (q-p)) (y-x) = ‖y-x‖ by linarith)
  rw [ht,Angular.radial] at ht'
  rw [dist_eq_norm,dist_eq_norm,show y-q = x-p by rw [sub_eq_iff_eq_add.mp ht'];abel]

lemma radial_bound (h : q ≠ p)
    (hb : b = inner ℝ (unitDir (q-p)) (y-q)) :
    b ≤ dist y p - dist q p ∧
      (b = dist y p - dist q p → y = q + b • unitDir (q-p)) := by
  have hv := sub_ne_zero.mpr h
  rw [dist_eq_norm,dist_eq_norm]
  have hh := unit_norm hv
  have he : inner ℝ (unitDir (q-p)) (y-p) = b + ‖q-p‖ := by
    rw [show y-p = y-q + (q-p) by abel,inner_add_right,←hb,unit hv]
  refine ⟨by linarith [test hh (y-p)],?_⟩
  intro hg
  have h' := equality hh (show inner ℝ (unitDir (q-p)) (y-p) = ‖y-p‖ by linarith)
  rw [hg,sub_smul,Angular.radial,←h']
  abel

lemma corner (c : Plane) (hp : p ≠ c) (hq : q ≠ c)
    (ht : dist x c + dist y c = dist p c + dist q c)
    (ha : a = inner ℝ (unitDir (c-p)) (x-p))
    (hb : b = inner ℝ (unitDir (q-c)) (y-q)) :
    b ≤ a ∧ (b = a → y = q + b • unitDir (q-c)) := by
  have hu : unitDir (p-c) = -unitDir (c-p) := by
    rw [unitDir,←neg_sub c p,norm_neg,smul_neg]
    rfl
  have h₁ := radial_bound hp (show -a = inner ℝ (unitDir (p-c)) (x-p) by
    rw [hu,inner_neg_left,ha])
  have h₂ := radial_bound hq hb
  exact ⟨by linarith [h₁.1,h₂.1],fun he => h₂.2 (by linarith [h₁.1,h₂.1])⟩

lemma project (A : Plane ≃ᵢ Plane) (q p x : Plane) :
    inner ℝ (unitDir (A q - A p)) (A x - A p) = inner ℝ (unitDir (q-p)) (x-p) := by
  have hs := norm_sub_sq_real (A q - A p) (A x - A p)
  have ht := norm_sub_sq_real (q-p) (x-p)
  simp only [sub_sub_sub_cancel_right,←dist_eq_norm,A.dist_eq] at hs ht
  rw [unitDir,unitDir,real_inner_smul_left,real_inner_smul_left,←dist_eq_norm,
    ←dist_eq_norm,A.dist_eq]
  congr 1
  linarith

lemma from_start (A : Plane ≃ᵢ Plane) (q p x : Plane) :
    inner ℝ (unitDir (q - A.symm p)) (A.symm x - A.symm p) =
      inner ℝ (unitDir (A q - p)) (x - p) := by
  simpa using project A.symm (A q) p x

end Comparison

end Stage
end Polygon.Transfer.NormalForm.Sectors
