import Polygon.OrbitHexWaveSommerfeldProduct

/-! Spatial slices as L² vectors with integrable square norms. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate

variable {k l : SpatialKernel} {A B : Operators Ambient}

def mirror (k : SpatialKernel) : SpatialKernel := fun x y => conj (k y x)

lemma Controlled.mirror (hk : Controlled k) : Controlled (Window.mirror k) := by
  refine ⟨continuous_star.measurable.comp (hk.1.comp measurable_swap),?_⟩
  obtain ⟨g,h,hg,hh,hb⟩ := hk.2
  exact ⟨h,g,hh,hg,fun x y => by simpa [Window.mirror,mul_comm] using hb y x⟩

def Controlled.column (hk : Controlled k) (y : Plane) : Ambient :=
  (hk.col_mem y).toLp _

lemma Controlled.column_ae (hk : Controlled k) (y : Plane) :
    ⇑(hk.column y) =ᵐ[volume] fun x => k x y := (hk.col_mem y).coeFn_toLp

lemma Controlled.column_bound (hk : Controlled k) :
    ∃ F : Plane → ℝ, Integrable F ∧ ∀ y, ‖hk.column y‖ ^ 2 ≤ F y := by
  obtain ⟨g,h,hg,hh,hb⟩ := hk.2
  let G := hg.toLp g
  refine ⟨fun y => ‖h y‖^2 * ‖G‖^2,?_,fun y => ?_⟩
  · simp only [sq]
    exact (hh.norm.integrable_mul hh.norm).mul_const _
  dsimp only
  rw [← mul_pow,← norm_smul]
  refine pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_norm_of_ae_le ?_) _
  filter_upwards [hk.column_ae y,hg.coeFn_toLp,Lp.coeFn_smul (h y) G] with x hx hx' hy
  rw [hx,hy,Pi.smul_apply]
  change ‖k x y‖ ≤ ‖h y * hg.toLp g x‖
  rw [hx',mul_comm]
  exact (hb x y).trans (Real.le_norm_self _)

lemma Controlled.inner_column (hk : Controlled k) (v : Ambient) (y : Plane) :
    ⟪v,hk.column y⟫_ℂ = ∫ x, conj (v x) * k x y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.column_ae y] with x hx
  simp [RCLike.inner_apply,hx,mul_comm]

lemma Controlled.column_inner (hk : Controlled k) (v : Ambient) (y : Plane) :
    ⟪hk.mirror.column y,v⟫_ℂ = ∫ x, k y x * v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.mirror.column_ae y] with x hx
  simp [RCLike.inner_apply,hx,Window.mirror,mul_comm]

lemma Controlled.contract_inner (hk : Controlled k) (hl : Controlled l) (y : Plane) :
    ⟪hl.mirror.column y,hk.column y⟫_ℂ = contract l k y y := by
  rw [hl.column_inner]
  apply integral_congr_ae
  filter_upwards [hk.column_ae y] with x hx using congrArg (l y x * ·) hx

lemma Controlled.coeff_measurable (hk : Controlled k) (v : Ambient) :
    Measurable (fun y => ⟪v,hk.column y⟫_ℂ) := by
  simp_rw [hk.inner_column]
  exact (StronglyMeasurable.integral_prod_left' (μ:=volume)
    ((continuous_star.measurable.comp
       ((Lp.stronglyMeasurable v).measurable.comp measurable_fst)).mul hk.1).stronglyMeasurable).measurable

lemma Controlled.countable {ι : Type} (b : HilbertBasis ι ℂ Ambient) : Countable ι := by
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  refine Pairwise.countable_of_isOpen_disjoint (s:=fun i => Metric.ball (b i) (1/2))
    ?_ (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  intro i j h
  refine Set.disjoint_left.mpr (fun z hz hz' => ?_)
  have he := norm_inner_le_norm (𝕜:=ℂ) (b i) (b i - b j)
  rw [inner_sub_right,b.orthonormal.2 h,sub_zero,inner_self_eq_norm_sq_to_K,
    b.orthonormal.norm_eq_one] at he
  simp only [one_pow,one_mul,RCLike.ofReal_one,norm_one,← dist_eq_norm] at he
  have ha : dist (b i) z < 1/2 := (dist_comm _ _).trans_lt (Metric.mem_ball.mp hz)
  have hb : dist z (b j) < 1/2 := Metric.mem_ball.mp hz'
  linarith [dist_triangle (b i) z (b j)]

end Polygon.Hexagon.Packet.Spectral.Window
