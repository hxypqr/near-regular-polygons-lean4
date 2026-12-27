import Polygon.OrbitWordParamConeLineBounds

/-! # Iterated integration by parts for the physical translation chart -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z}


variable {F : Fam Z} {P : Z → ℝ → ℝ}

def reciprocal (P : Z → ℝ → ℝ) (z : Z) (t : ℝ) := (↑(deriv (P z) t):ℂ)⁻¹

def nextMode (P : Z → ℝ → ℝ) (F : Fam Z) : Fam Z :=
  along (F * fun _ => reciprocal P)

lemma next_piece (hP : Regular S P) (hg : ∀ z ∈ S, ∀ t ∈ Icc (0:ℝ) 1, deriv (P z) t ≠ 0)
    (hF : Piece S F) : Piece S (nextMode P F) :=
  (hF.mul (Piece.fixed (f:=reciprocal P) fun z hz =>
    (hP.slope.cast z hz).inv (Complex.ofReal_ne_zero.mpr (hg _ hz.1 _ hz.2)))).along

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
lemma next_flat (hf : flat F S) (P : Z → ℝ → ℝ) : flat (nextMode P F) S := by
  intro h hh z hz t ht
  have he : F h z * reciprocal P z =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hf h hh z hz t ht] with y hy
    simp only [Pi.mul_apply,hy,zero_mul]
  change deriv (F h z * reciprocal P z) =ᶠ[𝓝 t] fun _ => 0
  exact he.deriv.trans (Eventually.of_forall fun _ => deriv_const _ _)

def signal (P : Z → ℝ → ℝ) (F : Fam Z) (h : ℝ) (z : Z) (t : ℝ) :=
  F h z t * phase (P z t/h)

lemma signal_cont (hP : Regular S P) (hF : Piece S F)
    {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) {z : Z} (hz : z ∈ S) :
    ContinuousOn (signal P F h z) (uIcc (0:ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hc := (hF.smooth hh hz ht).continuousAt
  have hd := (hP.at_time hz ht).continuousAt
  exact (hc.mul (show ContinuousAt (fun u => phase (P z u/h)) t by unfold phase;fun_prop)).continuousWithinAt

def chart (P : Z → ℝ → ℝ) (F : Fam Z) (h : ℝ) (z : Z) :=
  ∫ t in (0:ℝ)..1, signal P F h z t

lemma step (hP : Regular S P) (hg : ∀ z ∈ S, ∀ t ∈ Icc (0:ℝ) 1, deriv (P z) t ≠ 0)
    (hF : Piece S F) (hf : flat F S)
    {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) {z : Z} (hz : z ∈ S) :
    ‖chart P F h z‖ = h * ‖chart P (nextMode P F) h z‖ := by
  let A := F * fun _ => reciprocal P
  let w := (h:ℂ)⁻¹ * Complex.I
  have ha : Piece S A := hF.mul (Piece.fixed (f:=reciprocal P) fun z hz =>
    (hP.slope.cast z hz).inv (Complex.ofReal_ne_zero.mpr (hg _ hz.1 _ hz.2)))
  have hu := signal_cont hP hF hh hz
  have hc := signal_cont hP (next_piece hP hg hF) hh hz
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (signal P A h z)
        (signal P (nextMode P F) h z t + w * signal P F h z t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h₁ := (ha.smooth hh hz ht).differentiableAt (by simp) |>.hasDerivAt
    have h₂ := ((((hP.at_time hz ht).differentiableAt (by simp)).hasDerivAt.div_const h).ofReal_comp.mul_const Complex.I).cexp
    have h₃ := Complex.ofReal_ne_zero.mpr (hg z hz t ht)
    have h₄ := Complex.ofReal_ne_zero.mpr hh.1.ne'
    convert h₁.mul h₂ using 1 <;> first | rfl | (simp only [signal,nextMode,along,w,A,
      Pi.mul_apply,phase,reciprocal,Complex.ofReal_div]; field_simp)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=signal P A h z) (f':=fun t => signal P (nextMode P F) h z t + w * signal P F h z t) hd
    ((hc.add (continuousOn_const.mul hu)).intervalIntegrable)
  have h₀ : signal P A h z 0 = 0 := by
    simp [signal,A,(hf h hh z hz 0 (by simp)).eq_of_nhds]
  have h₁ : signal P A h z 1 = 0 := by
    simp [signal,A,(hf h hh z hz 1 (by simp)).eq_of_nhds]
  have hc' : ContinuousOn (fun t => w * signal P F h z t) (uIcc (0:ℝ) 1) :=
    continuousOn_const.mul hu
  rw [intervalIntegral.integral_add hc.intervalIntegrable
    hc'.intervalIntegrable,intervalIntegral.integral_const_mul,
    h₁,h₀,sub_zero] at hi
  have hl : chart P (nextMode P F) h z = -(w * chart P F h z) :=
    eq_neg_of_add_eq_zero_left hi
  rw [hl,norm_neg,norm_mul,show ‖w‖ = h⁻¹ by simp [w,abs_of_pos hh.1],
    ← mul_assoc,mul_inv_cancel₀ hh.1.ne',one_mul]

theorem decay (hS : IsCompact S) (hP : Regular S P)
    (hg : ∀ z ∈ S, ∀ t ∈ Icc (0:ℝ) 1, deriv (P z) t ≠ 0) (hF : Piece S F)
    (hf : flat F S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ z ∈ S, ‖chart P F h z‖ ≤ C*h^k := by
  induction k generalizing F with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hF.bound hS
    refine ⟨C,hC,fun h hh z hz => ?_⟩
    have hi : ∀ t ∈ uIoc (0:ℝ) 1, ‖signal P F h z t‖ ≤ C := by
      rw [uIoc_of_le zero_le_one]
      intro t ht
      rw [signal,norm_mul,norm_phase,mul_one]
      exact hb h hh z hz t (Ioc_subset_Icc_self ht)
    simpa [chart] using intervalIntegral.norm_integral_le_of_norm_le_const hi
  | succ k ih =>
    obtain ⟨C,hC,hb⟩ := ih (next_piece hP hg hF) (next_flat hf P)
    refine ⟨C,hC,fun h hh z hz => ?_⟩
    rw [step hP hg hF hf hh hz]
    exact (mul_le_mul_of_nonneg_left (hb h hh z hz) hh.1.le).trans_eq (by ring)

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
