import Polygon.OrbitWordParamConeProduct

/-! # Cyclic radial cancellation and the central value of the cut amplitude -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} [NeZero n] (D : Circuit n (m+1))

def leftRadius (l s : Arms m) (x : V m) : Arms m :=
  fun i => radiusAt (l (i-1) - cuts s x (i-1)) (heights x (i-1))

def rightRadius (s : Arms m) (x : V m) : Arms m :=
  fun i => radiusAt (cuts s x i) (heights x i)

def incomingCut (l s : Arms m) : Arms m := fun i => l (i-1) - s (i-1)

def samples (G : Gates m) (l s : Arms m) (h p : ℝ) (x : V m)
    (i : Fin (m+1)) (e : Bool) :=
  (G i e).step n (D.angle i e) (rightRadius s x i) (leftRadius l s x i) h (frequency p x i)

def symbol (G : Gates m) (l s : Arms m) (h p : ℝ) (x : V m) :=
  mix D (fun i e => (2:ℝ) • samples D G l s h p x i e)

variable {l s : Arms m}

lemma mix_scale (c : Arms m) (u : Fin (m+1) → Bool → ℂ) :
    mix D (fun i e => c i • u i e) = (∏ i, c i) • mix D u := by
  simp only [mix,Complex.real_smul,Complex.ofReal_prod,prod_mul_distrib,mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma radial_cycle (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) :
    ∏ i, √(s i * incomingCut l s i) = radial l s := by
  have he : (∏ i, √(incomingCut l s i)) = ∏ i, √(l i - s i) :=
    Equiv.prod_comp (Equiv.subRight (1:Fin (m+1))) (fun i => √(l i - s i))
  simp only [radial,fun i => Real.sqrt_mul (hs i).1.le,prod_mul_distrib,he]

theorem center_eq (G : Gates m) (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (h p : ℝ) :
    radial l s • symbol D G l s h p 0 =
      mix D (responses D G s (incomingCut l s) h p) := by
  have he (i : Fin (m+1)) : leftRadius l s 0 i = incomingCut l s i := by
    rw [leftRadius,cuts_zero,heights_zero,Pi.zero_apply,radius_axis (sub_pos.mpr (hs _).2)]
    rfl
  have he' (i : Fin (m+1)) : rightRadius s 0 i = s i := by
    rw [rightRadius,cuts_zero,heights_zero,Pi.zero_apply,radius_axis (hs i).1]
  rw [←radial_cycle hs,symbol,←mix_scale]
  simp only [samples,he,he',frequency_zero,smul_smul,mul_comm _ (2:ℝ)]
  rfl

def Admits (a b : ℝ) (l s : Arms m) : Prop :=
  ∀ i, s i ∈ Set.Icc a b ∧ (l i - s i) ∈ Set.Icc a b

theorem Admits.inside {a b : ℝ} (ha : 0 < a) (hs : Admits a b l s) :
    ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i) :=
  fun i => ⟨ha.trans_le (hs i).1.1,sub_pos.mp (ha.trans_le (hs i).2.1)⟩

def CenterControl (a b ε : ℝ) (G : Gates m) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ l s : Arms m, Admits a b l s → ∀ h p, 0 < h → h ≤ 1 → ε ≤ p →
    ‖radial l s • symbol D G l s h p 0 - ↑(angular D)‖ ≤ M*h

theorem center_control (hn : 5 ≤ n) {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ∃ (G : Gates m) (M : ℝ), CenterControl D a b ε G M := by
  obtain ⟨G,M,hM,he⟩ := choose_gates D hn ha hb hε
  refine ⟨G,M,hM,fun l s hs h p hh hu hp => ?_⟩
  rw [center_eq D G (hs.inside ha)]
  exact he _ _ (fun i => (hs i).1) (fun i => (hs (i-1)).2) h p hh hu hp

end Cone

end Polygon.Transfer.NormalForm
