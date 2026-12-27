import Polygon.BridgeFourPeak

/-! # Projective change of clock for a scalar Brownian bridge

For positive endpoints a,b write d(t) = (1-t)a + tb and σ(t) = tb/d(t).
The map is an increasing bijection of the unit interval. After multiplying
by d(t)/√(ab) the bridge covariance is unchanged.
-/

noncomputable section
namespace Polygon
namespace Hinge.Tent.FourBridge
open Set MeasureTheory ProbabilityTheory Real Filter Topology CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
local instance : IsGaussian standardReal := standardReal_spec.gaussian

structure Clock where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

namespace Clock
variable (c : Clock)

def d (t : Time) := (1-t.val)*c.a + t.val*c.b

lemma pos (t : Time) : 0 < c.d t := by
  unfold d
  rcases t.property.1.eq_or_lt with ht|ht
  · rw [← ht,sub_zero,one_mul,zero_mul,add_zero]
    exact c.ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) c.ha.le)
    (mul_pos ht c.hb)

def σ (t : Time) : Time :=
  ⟨t.val*c.b/c.d t,div_nonneg (mul_nonneg t.property.1 c.hb.le) (c.pos _).le,
    (div_le_one (c.pos _)).mpr (le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr t.property.2) c.ha.le))⟩

lemma cont : Continuous c.σ :=
  (show Continuous (fun t : Time => t.val*c.b/c.d t) from
    (continuous_subtype_val.mul continuous_const).div
      (by unfold d; fun_prop) (fun t => (c.pos t).ne')).subtype_mk _

lemma mono : Monotone c.σ := by
  intro t u h
  change t.val*c.b/c.d t ≤ u.val*c.b/c.d u
  rw [div_le_div_iff₀ (c.pos t) (c.pos u)]
  unfold d
  linarith only [mul_le_mul_of_nonneg_right (show t.val ≤ u.val from h)
    (mul_pos c.ha c.hb).le]

lemma initial : c.σ start = start := by
  apply Subtype.ext
  change 0 * c.b / c.d start = 0
  simp

lemma terminal : c.σ finish = finish := by
  apply Subtype.ext
  change 1 * c.b / ((1-1)*c.a+1*c.b) = 1
  simp [c.hb.ne']

lemma onto : Function.Surjective c.σ := by
  intro t
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc (show start ≤ finish from zero_le_one)
    c.cont.continuousOn (show t ∈ Icc (c.σ start) (c.σ finish) by
      rw [c.initial,c.terminal]
      exact t.property)
  exact ⟨u,hu⟩

def scale (t : Time) := c.d t / sqrt (c.a*c.b)

lemma s_pos (t : Time) : 0 < c.scale t := div_pos (c.pos t) (sqrt_pos_of_pos (mul_pos c.ha c.hb))

lemma covariance (s t : Time) :
    c.scale s * c.scale t * ((c.σ s).val - (c.σ s).val * (c.σ t).val) +
      s.val * t.val = s.val := by
  have hab := mul_pos c.ha c.hb
  have hs := c.pos s
  have ht := c.pos t
  have hq := sqrt_pos_of_pos hab
  simp only [scale,σ]
  field_simp
  rw [sq_sqrt hab.le]
  unfold d
  ring

def move : RPath →L[ℝ] RPath where
  toFun γ := ⟨fun t => c.scale t * scalarLoop γ (c.σ t) + t.val * γ finish,by
    have h := c.cont
    have ht : Continuous c.scale := by unfold scale d; fun_prop
    exact (ht.mul ((scalarLoop γ).continuous.comp h)).add
      (continuous_subtype_val.mul continuous_const)⟩
  map_add' γ η := by ext t; simp; ring
  map_smul' k γ := by ext t; simp; ring
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have ht : Continuous c.scale := by unfold scale d; fun_prop
    change Continuous (fun z : RPath × Time =>
      c.scale z.2 * scalarLoop z.1 (c.σ z.2) + z.2.val * z.1 finish)
    have h := c.cont
    fun_prop

lemma move_apply (γ : RPath) (t : Time) :
    c.move γ t = c.scale t * scalarLoop γ (c.σ t) + t.val * γ finish := rfl

lemma pin_move (γ : RPath) (t : Time) :
    scalarLoop (c.move γ) t = c.scale t * scalarLoop γ (c.σ t) := by
  rw [scalarLoop_apply,move_apply,move_apply,move_apply,c.initial,c.terminal]
  have h₀ : scalarLoop γ start = 0 := by simp [scalarLoop_apply,start]
  have h₁ : scalarLoop γ finish = 0 := by simp [scalarLoop_apply,finish]
  rw [h₀,h₁,show start.val = 0 from rfl,show finish.val = 1 from rfl]
  ring

end Clock
end Hinge.Tent.FourBridge
end Polygon
