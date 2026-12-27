import Polygon.CornerRateTail

/-! Quantitative exactness criterion from the two support constraints
at the ends of a side, and the cutoff values at regular polygons. -/

noncomputable section
namespace Polygon.CornerRate
open Real Set Metric

def factor (δ : ℝ) := max 1 (tan (δ/2))

lemma factor_ge_one (δ : ℝ) : 1 ≤ factor δ := le_max_left _ _

private lemma half_angle {δ : ℝ} (h₀ : 0 < δ) (hπ : δ < π) :
    tan (δ/2) * sin δ = 1 - cos δ := by
  have hcos : 0 < cos (δ/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have h : 2*(δ/2) = δ := by ring
  have hs := sin_two_mul (δ/2)
  have hc := cos_two_mul (δ/2)
  rw [h] at hs hc
  rw [tan_eq_sin_div_cos,hs,hc]
  field_simp
  linarith only [sin_sq_add_cos_sq (δ/2)]

/-- In coordinates centered at the enclosing disk and adapted to the
side, z is the outward abscissa of the endpoint and Y its ordinate.
The adjacent normal attains its support at (X,T) on the path hull. -/
structure EndSupport (R δ z : ℝ) : Prop where
  pos : 0 < δ
  lt_pi : δ < π
  contact : ∃ X T Y : ℝ, X^2 + T^2 ≤ R^2 ∧ T ≤ Y ∧ Y ≤ R ∧
    z*sin δ + Y*cos δ ≤ X*sin δ + T*cos δ

lemma EndSupport.bound {R δ z : ℝ} (hR : 0 ≤ R) (h : EndSupport R δ z) :
    z ≤ R * factor δ := by
  obtain ⟨X,T,Y,hball,hT,hY,hz⟩ := h.contact
  have hs := sin_pos_of_pos_of_lt_pi h.pos h.lt_pi
  by_cases hc : 0 ≤ cos δ
  · have hX : X ≤ R := le_of_sq_le_sq (by linarith [sq_nonneg T]) hR
    have hzx : z ≤ X := by
      apply (mul_le_mul_iff_left₀ hs).mp
      linarith only [hz,mul_le_mul_of_nonneg_right hT hc]
    exact (hzx.trans hX).trans (le_mul_of_one_le_right hR (factor_ge_one δ))
  have hproj : X*sin δ + T*cos δ ≤ R := by
    apply le_of_sq_le_sq _ hR
    have hunit : (X^2+T^2)*(sin δ^2+cos δ^2) ≤ R^2 := by
      rwa [sin_sq_add_cos_sq,mul_one]
    linarith only [hunit,sq_nonneg (X*cos δ-T*sin δ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 1 (tan (δ/2))) hR)
  apply (mul_le_mul_iff_left₀ hs).mp
  rw [mul_assoc,half_angle h.pos h.lt_pi]
  linarith only [hz,hproj,mul_le_mul_of_nonpos_right hY (not_le.mp hc).le]

/-- The width of the outer polygon's side is controlled by two
independent support contacts. The abscissae use opposite signs. -/
def Face (R δ ε w : ℝ) : Prop :=
  ∃ x y : ℝ, w = x+y ∧ EndSupport R δ x ∧ EndSupport R ε y

lemma Face.shorter {R δ ε w ℓ s a : ℝ} (h : Face R δ ε w)
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hcut : a*(factor δ + factor ε) ≤ 2*ℓ)
    (hfit : 2*s*R < a) : s*w < ℓ := by
  obtain ⟨x,y,rfl,hx,hy⟩ := h
  have hsum : 0 < factor δ + factor ε := by linarith [factor_ge_one δ,factor_ge_one ε]
  have hw := mul_le_mul_of_nonneg_left (add_le_add (hx.bound hR) (hy.bound hR)) hs
  linarith only [hw,mul_lt_mul_of_pos_right hfit hsum,hcut]

/-- The geometric identity only has to hold before any side collapses.
An unavailable or degenerate face can be recorded with zero width. -/
theorem exact_of_contacts {ι : Type*} {a t : ℝ} {G : Prop}
    {H : Set Plane} (ℓ δ ε w : ι → ℝ)
    (hℓ : ∀ i, 0 < ℓ i)
    (hcut : ∀ i, a*(factor (δ i) + factor (ε i)) ≤ 2*ℓ i)
    (hfaces : ∀ c R, 0 ≤ R → H ⊆ closedBall c R → ∀ i,
      w i = 0 ∨ Face R (δ i) (ε i) (w i))
    (hformula : (∀ i, sqrt (2*t)*w i < ℓ i) → G)
    (hfit : Fits a t H) : G := by
  obtain ⟨c,R,hR,hsub,hfit⟩ := hfit
  apply hformula
  intro i
  rcases hfaces c R hR hsub i with hz|hf
  · simpa only [hz,mul_zero] using hℓ i
  · exact hf.shorter hR (sqrt_nonneg _) (hcut i) hfit

def regularCut (n : ℕ) := 1 / factor (2*π/n)

theorem cut_triangle : regularCut 3 = 1 / sqrt 3 := by
  unfold regularCut factor
  rw [show 2*π/(↑(3:ℕ):ℝ)/2 = π/3 by push_cast; ring,tan_pi_div_three,
    max_eq_right (Real.le_sqrt_of_sq_le (by norm_num))]

theorem cut_polygon {n : ℕ} (hn : 4 ≤ n) : regularCut n = 1 := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hx : 2*π/n/2 ≤ π/4 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  have h₁ : 2*π/n/2 ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [pi_pos,(show 0 < 2*π/n/2 by positivity)],by linarith [pi_pos]⟩
  have h₂ : π/4 ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have ht := strictMonoOn_tan.monotoneOn h₁ h₂ hx
  rw [tan_pi_div_four] at ht
  rw [regularCut,factor,max_eq_left ht,div_one]

theorem regular_margin {n : ℕ} (hn : 3 ≤ n) : (11:ℝ)/20 < regularCut n := by
  rcases hn.eq_or_lt with rfl|h
  · rw [cut_triangle,lt_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [cut_polygon h]
  norm_num

open Filter Topology

private theorem factor_limit {X : Type*} {l : Filter X} {δ : X → ℝ} {n : ℕ}
    (hn : 3 ≤ n) (hδ : Tendsto δ l (𝓝 (2*π/n))) :
    Tendsto (fun x => factor (δ x)) l (𝓝 (factor (2*π/n))) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hx : 2*π/n/2 < π/2 := by
    rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2),div_lt_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hn' pi_pos.le,pi_pos]
  have hcos := cos_pos_of_mem_Ioo (x:=2*π/n/2)
    ⟨by linarith [pi_pos,(show 0 < 2*π/n/2 by positivity)],hx⟩
  have ht := (continuousAt_tan.mpr hcos.ne').tendsto.comp (hδ.div_const 2)
  have hc : Continuous (fun x : ℝ => max 1 x) := by fun_prop
  exact (hc.tendsto _).comp ht

/-- A strict common cutoff persists as the side data approach those
of a unit-side regular polygon. -/
theorem uniform_cut {X ι : Type*} [Finite ι] {l : Filter X} {n : ℕ} {a : ℝ}
    (hn : 3 ≤ n) (ha : a < regularCut n) {ℓ δ ε : X → ι → ℝ}
    (hl : ∀ i, Tendsto (fun x => ℓ x i) l (𝓝 1))
    (hδ : ∀ i, Tendsto (fun x => δ x i) l (𝓝 (2*π/n)))
    (hε : ∀ i, Tendsto (fun x => ε x i) l (𝓝 (2*π/n))) :
    ∀ᶠ x in l, ∀ i, a*(factor (δ x i) + factor (ε x i)) < 2*ℓ x i := by
  rw [regularCut,lt_div_iff₀ (zero_lt_one.trans_le (factor_ge_one _))] at ha
  rw [eventually_all]
  intro i
  exact (((factor_limit hn (hδ i)).add (factor_limit hn (hε i))).const_mul a).eventually_lt
    ((hl i).const_mul 2) (by linarith)

end Polygon.CornerRate
