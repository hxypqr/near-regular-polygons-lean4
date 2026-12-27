import Polygon.OrbitSectorWedge
import Polygon.BridgeOriented

/-! # Positive-height formula from the conditioned scalar bridge law -/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian
local instance : IsProbabilityMeasure standard := standard_raw.gaussian.isProbabilityMeasure

def oneWall (n : ℕ) (x : ℝ) :=
  {p : Curve × Curve | peak (Tent.left (Chord.slope n) p.1 p.2) < x/sqrt 2}

lemma oneWall_meas (n : ℕ) (x : ℝ) : MeasurableSet (oneWall n x) := by
  have hc : Continuous (fun p : Curve × Curve => Tent.left (Chord.slope n) p.1 p.2) :=
    continuous_fst.neg.sub (continuous_snd.const_smul (Chord.slope n))
  exact (isOpen_lt (continuous_peak.comp hc) continuous_const).measurableSet

lemma projection_max (p : Construction.Pair) (hp : planar p start = 0) (θ c : ℝ) :
    Angle.maximum θ p < c ↔
      ∀ t, cos θ * scalarLoop p.1 t + sin θ * scalarLoop p.2 t < c := by
  have h₀ : p.1 start = 0 := by simpa [planar_apply,xy_zero] using congrArg (fun z => z 0) hp
  have h₁ : p.2 start = 0 := by simpa [planar_apply,xy_one] using congrArg (fun z => z 1) hp
  have hu (u : Time) : Tangential.face θ (pin (planar p) u) =
      cos θ * scalarLoop p.1 u + sin θ * scalarLoop p.2 u := by
    simp [Tangential.face,pin,scalarLoop_apply,h₀,h₁,planar_apply,xy_zero,xy_one,
      show endpoint = finish from rfl]
  obtain ⟨y,hy,hy',hub⟩ := support_max (Angle.compact p) ⟨_,Angle.bridge.origin p⟩ θ
  constructor
  · intro h t
    rw [← hu]
    exact (hub _ (show pin (planar p) t ∈ Angle.bridge.path p from mem_range_self t)).trans_lt h
  intro h
  obtain ⟨t,rfl⟩ := hy
  rw [Angle.maximum,← hy',hu]
  exact h t

variable {n : ℕ} {x ε : ℝ}

lemma oneWall_iff (hn : 3 ≤ n) (p : Construction.Pair) (hp : planar p start = 0) :
    p ∈ Above ε (oneWall n x) ↔
      Angle.maximum (π/2) p < ε ∧
      Angle.maximum (π/2+turn n) p < sin (turn n) * (x/sqrt 2) + cos (turn n) * ε := by
  have hs := sin_pos_of_pos_of_lt_pi (turn_mem hn).1 (turn_mem hn).2
  have he : Chord.slope n = cos (turn n) / sin (turn n) := by
    rw [Chord.slope,cot_eq_cos_div_sin,turn,mul_div_assoc]
  simp only [Above,oneWall,mem_setOf_eq,projection_max p hp,cos_pi_div_two,sin_pi_div_two,
    zero_mul,one_mul,zero_add,strict_peak,and_congr_right_iff]
  intro _
  apply forall_congr'
  intro t
  change -scalarLoop p.1 t - Chord.slope n * (ε - scalarLoop p.2 t) < x/sqrt 2 ↔ _
  rw [he,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two]
  field_simp
  constructor <;> intro h <;> linarith

lemma oneWall_probability (hn : 3 ≤ n) (hε : 0 < ε)
    (hx : 0 < sin (turn n) * (x/sqrt 2) + cos (turn n) * ε) :
    standard.real (Above ε (oneWall n x)) =
      Angle.survivor (turn n) 0 (ε, sin (turn n) * (x/sqrt 2) + cos (turn n) * ε) := by
  rw [← Angle.survivor_rotation (turn n) (π/2),Angle.survivor,Angle.jointCDF]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [(standardBrownian Kernel.heat_diagonal).wiener.start,
    Sector.no_atom (π/2) hε,Sector.no_atom (π/2+turn n) hx] with p hp h₀ h₁
  apply propext
  change p ∈ Above ε (oneWall n x) ↔ Angle.maximum (π/2) p ≤ ε ∧
    Angle.maximum (π/2 + turn n) p ≤ sin (turn n)*(x/sqrt 2) + cos (turn n)*ε
  rw [oneWall_iff hn p hp,lt_iff_le_and_ne,lt_iff_le_and_ne (a:=Angle.maximum (π/2+turn n) p),
    and_iff_left h₀,and_iff_left h₁]

lemma oneWall_joint (n : ℕ) [NeZero n] (x ε : ℝ) :
    Wedge.probability (joint n) x ε = measure.real {p | (b p.1,height ε p) ∈ oneWall n x} := by
  let U := fun p : Ω => peak (Tent.left (Chord.slope n) (b p.1) (height ε p))
  have hm : Measurable U :=
    continuous_peak.measurable.comp (((excursion (Chord.slope n)).measurable.neg).sub
      (((joint n).meas_Y ε).const_smul (Chord.slope n)))
  have hs : MeasurableSet {p | x/sqrt 2 ≤ U p} := measurableSet_le measurable_const hm
  change 1 - measure.real {p | x/sqrt 2 ≤ U p} = measure.real {p | U p < x/sqrt 2}
  rw [← probReal_compl_eq_one_sub hs]
  congr 1
  ext p
  simp

theorem Conditioned.wedge [NeZero n] (h : Conditioned) (hn : 3 ≤ n) :
    Wedge.Formula (joint n) ((n:ℝ)/(n-2:ℝ)) := by
  apply Sector.wedge_formula hn
  intro x hx _
  have hs := sin_pos_of_pos_of_lt_pi (turn_mem hn).1 (turn_mem hn).2
  have hl : ∀ᶠ e in 𝓝 (0:ℝ), 0 < sin (turn n) * (x/sqrt 2) + cos (turn n) * e :=
    (show Continuous (fun e => sin (turn n) * (x/sqrt 2) + cos (turn n) * e) by
      fun_prop).continuousAt.eventually (lt_mem_nhds (by simp;positivity))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hl] with e (he : 0 < e) h'
  rw [← oneWall_probability hn he h',h e he _ (oneWall_meas n x),oneWall_joint,
    mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),neg_mul,mul_comm]

end Hinge.Tent.FourBridge
end Polygon
