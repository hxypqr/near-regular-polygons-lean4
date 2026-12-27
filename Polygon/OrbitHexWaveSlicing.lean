import Polygon.OrbitHexWaveNestedBand
import Polygon.OrbitHexWaveSchedule

/-! Band insertion at every slice before resolving the spatial partition.
The operator reassembly is exact. Error accumulation depends on the
number of times, independently of the number of spatial paths. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Tail Transfer Finset
attribute [local instance] pathFinite

variable (K : Body) {C D : Cutoff}

def roll (F : ℝ → Operators (Mass K)) : List Step → Operators (Mass K)
  | [] => 1
  | a :: l => F a.dt * roll F l

def sliced (F : ℝ → Operators (Mass K)) :
    (l : List Step) → Paths l → Operators (Mass K)
  | [],_ => 1
  | a :: l,(j,p) => F a.dt * ((a.cuts.mask j).op K * sliced F l p)

theorem sliced_resolution (F : ℝ → Operators (Mass K)) (l : List Step) :
    ∑ p : Paths l, sliced K F l p = roll K F l := by
  induction l with
  | nil =>
    change (∑ _ : Unit, (1 : Operators (Mass K))) = 1
    simp
  | cons a l ih =>
    change (∑ p : Fin a.count × Paths l, F a.dt *
      ((a.cuts.mask p.1).op K * sliced K F l p.2)) = F a.dt * roll K F l
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,ih]
    rw [← sum_mul,a.cuts.sum,one_mul]

def nested (D : Cutoff) (h t : ℝ) := U K t * band K D h

theorem Surrounds.resolve (H : Surrounds D C) (h : ℝ) (l : List Step) :
    roll K (nested K D h) l * band K C h = U K (time l) * band K C h := by
  induction l with
  | nil => rw [roll,time,initial]
  | cons a l ih =>
    rw [roll,mul_assoc,ih,nested,mul_assoc,← mul_assoc (band K D h),band_commute,
      mul_assoc (U K (time l)),H.absorb,← mul_assoc,group,time]

theorem Surrounds.nested_bound (H : Surrounds D C) (h t : ℝ) : ‖nested K D h t‖ ≤ 1 :=
  (norm_mul_le (U K t) (band K D h)).trans
    ((mul_le_of_le_one_left (norm_nonneg (band K D h))
    (U_bound K t)).trans (H.contracts K h))

variable {K} {F G : ℝ → Operators (Mass K)}

theorem roll_bound (hf : ∀ t, ‖F t‖ ≤ 1) (l : List Step) : ‖roll K F l‖ ≤ 1 := by
  induction l with
  | nil =>
    rw [roll]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  | cons a l ih =>
    rw [roll]
    exact (norm_mul_le (F a.dt) (roll K F l)).trans
      ((mul_le_of_le_one_left (norm_nonneg (roll K F l))
      (hf a.dt)).trans ih)

theorem roll_error {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 1)
    (hf : ∀ t, ‖F t‖ ≤ 1) (h : ∀ t, ‖F t - G t‖ ≤ ε) (l : List Step) :
    ‖roll K F l - roll K G l‖ ≤ ε * 3 ^ l.length := by
  induction l with
  | nil =>
    rw [roll,roll,sub_self,List.length_nil,pow_zero,mul_one]
    apply ContinuousLinearMap.opNorm_le_bound _ he
    intro v
    rw [_root_.zero_apply,norm_zero]
    positivity
  | cons a l ih =>
    have hg : ‖G a.dt‖ ≤ 2 := by
      have hd := norm_sub_le (F a.dt) (F a.dt - G a.dt)
      rw [sub_sub_cancel] at hd
      linarith [hf a.dt,h a.dt]
    have h₁ := (norm_mul_le (F a.dt - G a.dt) (roll K F l)).trans
      ((mul_le_of_le_one_right (norm_nonneg (F a.dt - G a.dt)) (roll_bound hf l)).trans (h a.dt))
    have h₂ := (norm_mul_le (G a.dt) (roll K F l - roll K G l)).trans
      (mul_le_mul hg ih (norm_nonneg (roll K F l - roll K G l)) (by norm_num))
    have hx := (norm_add_le ((F a.dt - G a.dt) * roll K F l)
      (G a.dt * (roll K F l - roll K G l))).trans (add_le_add h₁ h₂)
    rw [sub_mul,mul_sub,sub_add_sub_cancel] at hx
    rw [roll,roll,List.length_cons,pow_succ]
    exact hx.trans (by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n:=l.length)])

end Polygon.Hexagon.Packet.Spectral
