import Polygon.OrbitHexWaveSommerfeldAnnulusUnion

/-! Compressing a physical kernel by two moving masks supported on finite
unions of angular intervals. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate CornerRate.Sector
open CornerRate.Angle.Sommerfeld
variable {δ R a b h d C : ℝ}

open Tail Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {F : Plane → Plane} {T W : ℝ} {K : SpatialKernel} {A : Operators Ambient}
  {u v : FilterMask} {J : ℕ}

structure Slices (u : FilterMask) (F : Plane → Plane) (a : ℝ) (J : ℕ) : Prop extends Mask u where
  windows : ∃ S : Finset ℝ, S.card ≤ J ∧
    ∀ x, u.f x ≠ 0 → ∃ b ∈ S, Sector.azimuth (F x) ∈ Icc (b-a) (b+a)

lemma Slice.slices {b : ℝ} (hu : Slice u F a b) (hJ : 1 ≤ J) : Slices u F a J := by
  classical
  exact ⟨hu.toMask,{b},by simpa using hJ,fun x hx => ⟨b,by simp,hu.window x hx⟩⟩

lemma Spread.many (H : Spread F δ R h T C K) (ha : 0 < a)
    (hu : Slices u F a J) (hv : Slices v F a J) :
    ∃ S U : Finset ℝ, Multi F δ R a (((J:ℝ)+1)*a) S U h T C (tint u K v) := by
  obtain ⟨S,hs,hs'⟩ := hu.windows
  obtain ⟨U,ht,ht'⟩ := hv.windows
  have le {n : ℕ} (hn : n ≤ J) : (n : ℝ)*a ≤ ((J:ℝ)+1)*a :=
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hn).trans (lt_add_one _).le) ha.le
  refine ⟨S,U,⟨H.preserve,H.embed,H.gap,H.radius,H.step,H.cost,?_⟩,ha,by positivity,
    le hs,le ht,?_⟩
  · intro x y hxy
    obtain ⟨hx,hy,hr,hs,hb⟩ := H.active x y (right_ne_zero_of_mul (left_ne_zero_of_mul hxy))
    exact ⟨hx,hy,hr,hs,(tint_bound hu.toMask hv.toMask K x y).trans hb⟩
  intro x y hxy
  obtain ⟨hx,hy,hr,hs,_⟩ := H.active x y (right_ne_zero_of_mul (left_ne_zero_of_mul hxy))
  obtain ⟨b,hb,hb'⟩ := hs' x (left_ne_zero_of_mul (left_ne_zero_of_mul hxy))
  obtain ⟨c,hc,hc'⟩ := ht' y (right_ne_zero_of_mul hxy)
  exact ⟨⟨b,hb,⟨hx,by simpa [mem_closedBall] using hr⟩,hb'⟩,
    ⟨c,hc,⟨hy,by simpa [mem_closedBall] using hs⟩,hc'⟩⟩

def multiCost (R C W : ℝ) (J : ℕ) :=
  let p := ((J:ℝ)+1)*W
  budget R C + C*mass R*p + 5*C^2*mass R*R^2*p^2

lemma multiCost_pos (hr : 0 < R) (hc : 0 < C) (hw : 0 < W) (J : ℕ) :
    0 < multiCost R C W J := by
  have h₁ := budget_pos hr hc
  have h₂ := mass_pos hr
  dsimp [multiCost]
  positivity

private lemma inc {P Q : ℝ} (hP : Square A P) (h : P ≤ Q) : Square A Q :=
  fun ι b => ⟨(hP ι b).1,(hP ι b).2.trans h⟩

theorem Spread.group (H : Spread F δ R h T C K) (hk : Controlled K) (ha : Acts K A)
    (hw : 0 < W) (J : ℕ) :
    ‖A‖ ≤ multiCost R C W J ∧ Square A (multiCost R C W J/h) ∧
      ∀ a : ℝ, 0 < a → ∀ u v : FilterMask, Slices u F (W*a) J → Slices v F (W*a) J →
        ‖u.multiplier * A * v.multiplier‖ ≤ multiCost R C W J*a ∧
          Square (u.multiplier * A * v.multiplier) (multiCost R C W J*a^2/h) := by
  have hr := H.radius
  have hc := H.cost
  have he := mass_pos hr
  have hh := H.step.1
  let p := ((J:ℝ)+1)*W
  have hp : 0 < p := by unfold p;positivity
  have h₁ : 0 ≤ C*mass R*p := by positivity
  have h₂ : 0 ≤ 5*C^2*mass R*R^2*p^2 := by positivity
  have h₃ := budget_pos hr hc
  have eq : multiCost R C W J = budget R C + C*mass R*p + 5*C^2*mass R*R^2*p^2 := rfl
  have hb : budget R C ≤ multiCost R C W J := by rw [eq];linarith
  obtain ⟨hn,hs,_⟩ := H.estimates hk ha
  refine ⟨hn.trans hb,inc hs (div_le_div_of_nonneg_right hb hh.le),?_⟩
  intro a hw' u v hu hv
  obtain ⟨S,U,hm⟩ := H.many (mul_pos hw hw') hu hv
  have hi := tint_control hu.toMask hv.toMask hk
  have ht := tint_acts u v ha
  have hp' : ((J:ℝ)+1)*(W*a) = p*a := (mul_assoc _ _ _).symm
  refine ⟨(hm.norm hi ht).trans ?_,inc (hm.square hi ht) ?_⟩
  · rw [hp',←mul_assoc,eq]
    exact mul_le_mul_of_nonneg_right (by linarith) hw'.le
  rw [hp',mul_pow,←mul_assoc,eq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hh.le

end Polygon.Transfer.NormalForm.Sectors.Annulus

