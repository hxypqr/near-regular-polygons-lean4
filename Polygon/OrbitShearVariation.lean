import Polygon.OrbitShearLeaf

/-! A physical winding represents a family of lengths on the moving
marked chart. Matching the endpoint frames near zero identifies the
differential, including the correction when the initial tile is negative. -/
noncomputable section
namespace Polygon.Transfer.Shear.Label
open Real Filter Topology Module OrbitMark OrbitMark.Closing
variable {n a : ℕ} [NeZero n] {A : Piece n → Prop} (D : Label n A)

def exponent (t : ℝ) :=
  (-cot t - Y n D.chord D.b / X n D.chord D.b) / Closing.scale n

def numerator (z : ℝ × ℝ) :=
  (D.word.eval z).numerator (vertex n (stop D.chord D.j) - vertex n D.j)
    (vertex n (stop D.chord D.j)) (read (stop D.chord D.j) - read D.j).toLinearMap

def form (t : ℝ) : Dual ℝ ↥(space n) :=
  (-sin t / X n D.chord D.b) • D.numerator (D.exponent t,D.b)

lemma polynomial (x : space n) : ∃ d, Grid.Degree d (fun z => D.numerator z x) :=
  D.word.numerator_polynomial _ _ _ x

theorem recover (hn : 5 ≤ n) (ha : 0 < a) :
    D.exponent (D.angleAt a) = a ∧ -sin (D.angleAt a) / X n D.chord D.b = (D.len a)⁻¹ := by
  have hl := (D.root hn a).1
  have hsc := scale_pos hn
  have hp := x_pos hn D.positive D.chord
  have hh := (D.fits a ha).square hn D.winding
  obtain ⟨hx,hy⟩ := signed_coords hn ha D.positive hl hh
  change X n D.chord D.b = -D.len a * sin (D.angleAt a) at hx
  change Y n D.chord D.b + Closing.scale n*a*X n D.chord D.b =
    D.len a*cos (D.angleAt a) at hy
  have h₁ : sin (D.angleAt a) = -(X n D.chord D.b / D.len a) := by
    field_simp
    linarith
  have h₂ : cos (D.angleAt a) = (Y n D.chord D.b + Closing.scale n*a*X n D.chord D.b) /
      D.len a := by rw [hy];field_simp
  rw [exponent,cot_eq_cos_div_sin,h₁,h₂]
  constructor <;> field_simp
  ring

/-- A common Euclidean frame for the two developed moving endpoints.
The matching is required only as a germ along each line. -/
structure Motion where
  transitions : space n → Segment ↥(space n) → ℝ → Plane ≃ᵢ Plane
  frames : ∀ x, D.word.compatible (transitions x) x
  marked : ∀ a : ℕ, 0 < a → ∀ x : space n, ∀ᶠ s in 𝓝 (0:ℝ), ∃ g : Plane ≃ᵢ Plane,
    point (D.leg a).start (s • x) = g (endpoint x D.j s) ∧
    unfolded (D.leg a).finish (D.leg a).word (s • x) =
      g (D.word.travel (transitions x) (a,D.b) s (endpoint x (stop D.chord D.j) s))

variable {D}

theorem Motion.first (M : D.Motion) (hn : 5 ≤ n) (ha : 0 < a) (x : space n) :
    HasDerivAt (fun s : ℝ => (D.leg a).length (s • x)) (D.form (D.angleAt a) x) 0 := by
  have he := D.word.length_square (M.transitions x) (M.frames x) (a,D.b)
    (endpoint_first x D.j) (endpoint_first x (stop D.chord D.j))
    (read (stop D.chord D.j) - read D.j).toLinearMap rfl
  simp only [endpoint_zero,Int.cast_natCast] at he
  have he' : HasDerivAt (fun s : ℝ => (D.leg a).length (s • x) ^ 2)
      (2 * D.numerator (a,D.b) x) 0 := by
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [M.marked a ha x] with s hs
    obtain ⟨g,hp,hq⟩ := hs
    rw [Leg.length,hp,hq,← dist_eq_norm,g.dist_eq,dist_eq_norm]
  have h := (((D.leg a).smooth (by omega)).differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasFDerivAt (D.leg a).length (fderiv ℝ (D.leg a).length 0) ((0:ℝ) • x) :=
    by rwa [zero_smul]
  have hu := hd.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const x)
  rw [one_smul] at hu
  have hh := (hu.pow 2).unique he'
  simp only [Nat.cast_ofNat,show 2-1 = (1:ℕ) from rfl,pow_one,Function.comp_apply,zero_smul] at hh
  obtain ⟨he₁,he₂⟩ := D.recover hn ha
  rw [form,LinearMap.smul_apply,smul_eq_mul,he₁,he₂]
  convert! hu using 1
  have hl := (D.root hn a).1
  unfold len at *
  field_simp
  linarith

end Polygon.Transfer.Shear.Label
