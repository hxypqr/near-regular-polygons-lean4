import Polygon.OrbitHexPhysicalCos
import Polygon.OrbitHexPhysicalAngle

/-! Closed strict three-joint circuits.  Every angle, ordinary reflection
count and length is determined by the finite words. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

variable {b : ℕ} (hb : 0 < b) (o : Bool)

lemma alpha_ray (w : Fin 3 → Leg 6) (i : Fin 3) : alpha w i =
    look (w i).start (ray (w (i-1)).finish (w (i-1)).start (w (i-1)).word.reverse) := rfl

lemma betaRay_ray (w : Fin 3 → Leg 6) (i : Fin 3) : betaRay w i =
    look (w i).start (ray (w i).start (w i).finish (w i).word) := rfl

lemma eq_a₀ : alpha (legs hb o) 0 = look 0 (ray 0 2 ((w20 b o).reverse)) := by
  rw [alpha_ray]
  rfl

lemma z_a₀ : z 6 (alpha (legs hb o) 0) = if o then Y b else 1-Y b := by
  rw [eq_a₀]
  cases o
  · rw [z_poly,cosIalt hb,poly_neg,poly_alt]; rfl
  · rw [z_poly,cosI20 hb,poly_long]; rfl

lemma inside_a₀ : alpha (legs hb o) 0 ∈ Set.Ioo (0:ℝ) (wedge 6) := by
  rw [eq_a₀]
  apply angle_inside
  · change 1/4 < z 6 (look 0 (ray 0 2 ((w20 b o).reverse)))
    rw [← eq_a₀ hb o,z_a₀]
    split <;> linarith [(Y_bounds hb).1,(Y_bounds hb).2]
  change -1/2 < cos (look 0 (ray 0 2 ((w20 b o).reverse)))
  cases o
  · rw [cosIalt hb]
    have hp := rad_pos b
    have h : -(-√3/2/√(radicand b)) > 0 := by
      rw [neg_div,neg_div,neg_neg]
      positivity
    linarith
  · rw [cosI20 hb]
    have hp := rad_pos b
    exact lt_trans (by norm_num : (-(1:ℝ))/2 < 0) (by positivity)

lemma eq_b₀ : betaRay (legs hb o) 0 = look 0 (ray 0 1 (w01 17)) := by
  rw [betaRay_ray]
  rfl

lemma z_b₀ : z 6 (betaRay (legs hb o) 0) = X 17 := by
  rw [eq_b₀]
  rw [z_poly,cosO01 (by decide),poly_C]

lemma inside_b₀ : betaRay (legs hb o) 0 ∈ Set.Ioo (0:ℝ) (wedge 6) := by
  rw [eq_b₀]
  apply angle_inside
  · change 1/4 < z 6 (look 0 (ray 0 1 (w01 17)))
    rw [← eq_b₀ hb o,z_b₀]
    linarith [X_lower (by decide : 0 < 17)]
  change -1/2 < cos (look 0 (ray 0 1 (w01 17)))
  rw [cosO01 (by decide)]
  linarith [(C_bounds (by decide : 0 < 17)).1]

lemma eq_a₁ : alpha (legs hb o) 1 = look 1 (ray 1 0 ((w01 17).reverse)) := by
  rw [alpha_ray]
  rfl

lemma z_a₁ : z 6 (alpha (legs hb o) 1) = X 17 := by
  rw [eq_a₁]
  rw [z_poly,cosI01 (by decide),poly_in]

lemma inside_a₁ : alpha (legs hb o) 1 ∈ Set.Ioo (0:ℝ) (wedge 6) := by
  rw [eq_a₁]
  apply angle_inside
  · change 1/4 < z 6 (look 1 (ray 1 0 ((w01 17).reverse)))
    rw [← eq_a₁ hb o,z_a₁]
    linarith [X_lower (by decide : 0 < 17)]
  change -1/2 < cos (look 1 (ray 1 0 ((w01 17).reverse)))
  rw [cosI01 (by decide)]
  exact lt_trans (by norm_num : (-(1:ℝ))/2 < 0) (div_pos (by norm_num) (rad_pos _))

lemma eq_b₁ : betaRay (legs hb o) 1 = look 1 (ray 1 2 (w12 24)) := by
  rw [betaRay_ray]
  rfl

lemma z_b₁ : z 6 (betaRay (legs hb o) 1) = X 24 := by
  rw [eq_b₁]
  rw [z_poly,cosO12 (by decide),poly_C]

lemma inside_b₁ : betaRay (legs hb o) 1 ∈ Set.Ioo (0:ℝ) (wedge 6) := by
  rw [eq_b₁]
  apply angle_inside
  · change 1/4 < z 6 (look 1 (ray 1 2 (w12 24)))
    rw [← eq_b₁ hb o,z_b₁]
    linarith [X_lower (by decide : 0 < 24)]
  change -1/2 < cos (look 1 (ray 1 2 (w12 24)))
  rw [cosO12 (by decide)]
  linarith [(C_bounds (by decide : 0 < 24)).1]

lemma eq_a₂ : alpha (legs hb o) 2 = look 2 (ray 2 1 ((w12 24).reverse)) := by
  rw [alpha_ray]
  rfl

lemma z_a₂ : z 6 (alpha (legs hb o) 2) = X 24 := by
  rw [eq_a₂]
  rw [z_poly,cosI12 (by decide),poly_in]

lemma inside_a₂ : alpha (legs hb o) 2 ∈ Set.Ioo (0:ℝ) (wedge 6) := by
  rw [eq_a₂]
  apply angle_inside
  · change 1/4 < z 6 (look 2 (ray 2 1 ((w12 24).reverse)))
    rw [← eq_a₂ hb o,z_a₂]
    linarith [X_lower (by decide : 0 < 24)]
  change -1/2 < cos (look 2 (ray 2 1 ((w12 24).reverse)))
  rw [cosI12 (by decide)]
  exact lt_trans (by norm_num : (-(1:ℝ))/2 < 0) (div_pos (by norm_num) (rad_pos _))

lemma eq_b₂ : betaRay (legs hb o) 2 = look 2 (ray 2 0 (w20 b o)) := by
  rw [betaRay_ray]
  rfl

lemma z_b₂ : z 6 (betaRay (legs hb o) 2) = if o then 1-Y b else Y b := by
  rw [eq_b₂]
  cases o
  · rw [z_poly,cosOalt hb,poly_alt]; rfl
  · rw [z_poly,cosO20 hb,poly_neg,poly_S]; rfl

lemma inside_b₂ : betaRay (legs hb o) 2 ∈ Set.Ioo (0:ℝ) (wedge 6) := by
  rw [eq_b₂]
  apply angle_inside
  · change 1/4 < z 6 (look 2 (ray 2 0 (w20 b o)))
    rw [← eq_b₂ hb o,z_b₂]
    split <;> linarith [(Y_bounds hb).1,(Y_bounds hb).2]
  change -1/2 < cos (look 2 (ray 2 0 (w20 b o)))
  cases o
  · rw [cosOalt hb,lt_div_iff₀ (rad_pos b)]
    have h : √3 < √(radicand b) := by
      apply Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 3)
      exact_mod_cast (show 3 < radicand b by unfold radicand; omega)
    linarith
  · rw [cosO20 hb,S]
    have hp := rad_pos b
    conv_rhs => rw [neg_mul,neg_mul,neg_div,neg_neg]
    exact lt_trans (by norm_num : (-(1:ℝ))/2 < 0) (by positivity)

theorem strict : ∀ i, StrictJoint 6 (alpha (legs hb o) i) (betaRay (legs hb o) i) := by
  intro i
  have hy := Y_bounds hb
  have hx := X_lower (by decide : 0 < 17)
  have hx' := X_lower (by decide : 0 < 24)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
  · apply joint_of_z (inside_a₀ hb o) (inside_b₀ hb o)
    rw [z_a₀,z_b₀]
    split <;> linarith
  · apply joint_of_z (inside_a₁ hb o) (inside_b₁ hb o)
    rw [z_a₁,z_b₁]
    exact two_large
  · apply joint_of_z (inside_a₂ hb o) (inside_b₂ hb o)
    rw [z_a₂,z_b₂]
    split <;> linarith

def circuit : Circuit 6 3 where
  legs := legs hb o
  joins i := by fin_cases i <;> rfl
  strict := strict hb o

theorem angles : Angles (circuit hb o) (X 17) (X 24)
    (if o then Y b else 1-Y b) (if o then 1-Y b else Y b) :=
  ⟨z_a₀ hb o,z_b₀ hb o,z_a₁ hb o,z_b₁ hb o,z_a₂ hb o,z_b₂ hb o⟩

theorem hits_eq : (circuit hb o).hits =
    (w01 17).length + (w12 24).length + (48*b-1) := by
  rw [Circuit.hits,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (w01 17).length + ((w12 24).length + (w20 b o).length) = _
  rw [w20_length,add_assoc]

theorem ordinary_eq : ordinary (circuit hb true) = ordinary (circuit hb false) := by
  rw [ordinary,ordinary,hits_eq,hits_eq]
  simp [Fin.prod_univ_succ,circuit,legs,L01,L12,L20]

def Matches (P : Hexagon.Pair 6) : Prop := ∀ o, P.rep o = circuit hb o

theorem honeycomb {P : Hexagon.Pair 6} (hm : Matches hb P) : P.Honeycomb b := by
  constructor
  · rw [hm]; exact angles hb true
  · rw [hm]; exact angles hb false
  · rw [hm,hm]; exact ordinary_eq hb

end Polygon.Hexagon.Physical

