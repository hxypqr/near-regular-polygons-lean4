import Polygon.OrbitWordParamConePhysicalProduct

/-! # Matching the physical wave comparison to the normalized moving-site symbol -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}

open OrbitMark

namespace Slab
variable {n m : ℕ} [NeZero n]
variable (D : Circuit n (m+1)) (W : Fin (m+1) → Local)

def scaled (δ : Arms m) (x y : Fin (m+1) → Plane) (f T : Arms m) (h : ℝ) : ℂ :=
  ((↑(2*π*h):ℂ)⁻¹)^(m+1) * physical D W δ x y f T h

lemma mix_scaled (c : ℂ) (u : Fin (m+1) → Bool → ℂ) :
    mix D (fun i e => c * u i e) = c^(m+1) * mix D u := by
  rw [mix_factors,mix_factors]
  simp only [←mul_sub,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

theorem compare_scaled {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : Arms m) (x y : Fin (m+1) → Plane),
      (∀ i, Land (W i) (δ i) (x i) (y i)) → ∀ (f T : Arms m) (h : ℝ),
      0 < h → h ≤ 1 → (∀ i, ε ≤ f i) →
      ‖scaled D W δ x y f T h -
       mix D (fun i e => Sectors.front ((W i).g e) e (δ i) (x i) (y i) h (f i) (T i))‖ ≤
      C*h^j := by
  obtain ⟨B,hB,hb⟩ := compare_product D W hε (j+(m+1))
  let A := (2*π)^(m+1)*ε^(j+(m+1))
  have ha : 0 < A := by unfold A;positivity
  refine ⟨B/A,by positivity,fun δ x y hl f T h hh hu hf => ?_⟩
  have he : (fun i e => Sectors.front ((W i).g e) e (δ i) (x i) (y i) h (f i) (T i)) =
      (fun i e => (↑(2*π*h):ℂ)⁻¹ * packet W δ x y f T h i e) := by
    funext i e
    exact (profile_front _ _ _ _ _ _ _ _).symm
  rw [he,mix_scaled,scaled,←mul_sub,norm_mul,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*h)]
  have heq : ∀ N : ℝ, ((2*π*h)⁻¹)^(m+1) * N =
      ((ε/h)^(j+(m+1)) * N)/A*h^j := by
    intro N
    unfold A
    rw [div_pow,pow_add h,mul_pow,inv_pow]
    field_simp
    rw [mul_pow,mul_pow]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (hb δ x y hl f T h hh hu hf) ha.le) (by positivity)

def turns (z : space n) (i : Fin (m+1)) := Tail.Fan.delta z (Sectors.wall D i)
def entry (z : space n) (X : Fin (m+1) → Plane) (i : Fin (m+1)) :=
  Sectors.centerFrame z (Sectors.wall D i) (Sectors.backPoint D z X i)
def exitPoint (z : space n) (X : Fin (m+1) → Plane) (i : Fin (m+1)) :=
  Sectors.centerFrame z (Sectors.wall D i) (X i)
def atSites (z : space n) (X : Fin (m+1) → Plane) (f T : Arms m) (h : ℝ) :=
  scaled D W (turns D z) (entry D z X) (exitPoint D z X) f T h

def Valid (z : space n) (X : Fin (m+1) → Plane) :=
  ∀ i, Land (W i) (turns D z i) (entry D z X i) (exitPoint D z X i)

theorem compare_sites {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Body} {z : space n}, Tail.Fan.NormalData K z →
      ∀ X, Valid D W z X → ∀ (f T : Arms m) (h : ℝ),
      0 < h → h ≤ 1 → (∀ i, ε ≤ f i) →
      ‖atSites D W z X f T h - mix D (sitePulse D z (fun i => (W i).g) T h f X)‖ ≤
      C*h^j := by
  obtain ⟨C,hC,h⟩ := compare_scaled D W hε j
  refine ⟨C,hC,fun {_} {z} H X hx f T t ht hu hf => ?_⟩
  have hi : Sectors.internal D z X := fun i =>
    ⟨(Sectors.in_sector H _ _).mpr (hx i).2.1,(Sectors.in_sector H _ _).mpr (hx i).2.2.1⟩
  rw [←Sectors.chartPulse_eq D H _ _ _ _ _ hi]
  exact h _ _ _ hx _ _ t ht hu hf

end Slab


end Polygon.Transfer.NormalForm.Cone
