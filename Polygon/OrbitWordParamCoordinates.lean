import Polygon.OrbitWordParamFresnel
import Polygon.OrbitHexWaveCoordinates

/-! # The exact anchored cyclic phase for m + 1 legs -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Quadratic (multiplier multiplier_zero radius_split coeff coeff_pos plus minus plus_minus)

abbrev Arms (m : ℕ) := Fin (m+1) → ℝ

def stretch (l s z f : Arms m) (i : Fin (m+1)) :=
  z i * multiplier (l i) (s i) (f i) (f (i+1)) (z i)

def defect (l T s : Arms m) (i : Fin (m+1)) := l (i-1) - s (i-1) + s i - T i

def normalCoords (l T s z f : Arms m) : V m
  | .inl i => stretch l s z f i
  | .inr (.inl i) => plus (defect l T s i.succ) (f i.succ - f 0)
  | .inr (.inr i) => minus (defect l T s i.succ) (f i.succ - f 0)

lemma stretch_square {l s z f : Arms m} (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i))
    (hf : ∀ i, 0 < f i) (i : Fin (m+1)) :
    stretch l s z f i ^ 2 / 2 =
      f i * (radiusAt (s i) (z i) - s i) +
      f (i+1) * (radiusAt (l i - s i) (z i) - (l i - s i)) := by
  have hp := coeff_pos (hs i).1 (z i)
  have hq := coeff_pos (sub_pos.mpr (hs i).2) (z i)
  have hu := hf i
  have hv := hf (i+1)
  rw [stretch,multiplier,mul_pow,Real.sq_sqrt (by positivity),radius_split (hs i).1,
    radius_split (sub_pos.mpr (hs i).2)]
  ring


lemma Q_normal (l T s z f : Arms m) :
    Q (normalCoords l T s z f) =
      (∑ i, stretch l s z f i ^ 2 / 2) + ∑ i, defect l T s i * (f i - f 0) := by
  rw [Q,Fintype.sum_sum_type,Fintype.sum_sum_type]
  conv_rhs => rhs; rw [Fin.sum_univ_succ]
  simp only [sign,normalCoords,one_mul,neg_mul,neg_div,sub_self,mul_zero,zero_add,
    sum_neg_distrib,← sub_eq_add_neg,← sum_sub_distrib,plus_minus]

lemma sum_defect (l T s : Arms m) :
    (∑ i, defect l T s i) = (∑ i, l i) - ∑ i, T i := by
  have he : (∑ i, (l (i-1) - s (i-1))) = ∑ i, (l i - s i) :=
    Equiv.sum_comp (Equiv.subRight (1:Fin (m+1))) (fun i => l i - s i)
  rw [show (fun i => defect l T s i) = (fun i => (l (i-1) - s (i-1)) + s i - T i) by rfl,
    sum_sub_distrib,sum_add_distrib,he,sum_sub_distrib,sub_add_cancel]

theorem phase_exact {l T s z f : Arms m} (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i))
    (hf : ∀ i, 0 < f i) :
    cyclicPhase l T s z f = Q (normalCoords l T s z f) +
      f 0 * ((∑ i, l i) - ∑ i, T i) := by
  have he : (∑ i, f (i+1) * (radiusAt (l i - s i) (z i) - (l i-s i))) =
      ∑ i, f i * (radiusAt (l (i-1) - s (i-1)) (z (i-1)) - (l (i-1)-s (i-1))) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1:Fin (m+1)))
      (fun i => f i * (radiusAt (l (i-1) - s (i-1)) (z (i-1)) - (l (i-1)-s (i-1))))]
    simp [Equiv.addRight]
  rw [Q_normal,← sum_defect l T s,mul_sum]
  simp_rw [stretch_square hs hf]
  rw [sum_add_distrib,he,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  unfold cyclicPhase
  apply sum_congr rfl
  intro i _
  unfold defect
  ring

variable {n : ℕ} [NeZero n]

theorem actual_phase (hn : 3 ≤ n) (D : Circuit n (m+1)) (T s z f : Arms m) (hs : D.Cuts s)
    (hf : ∀ i, 0 < f i) :
    ∀ᶠ x in 𝓝 (0 : space n),
      let l := fun i => (D.legs i).length x
      cyclicPhase l T s z f = Q (normalCoords l T s z f) +
        f 0 * (totalLength D.legs x - ∑ i, T i) := by
  have he : ∀ᶠ x in 𝓝 (0 : space n),
      ∀ i, s i ∈ Set.Ioo (0:ℝ) ((D.legs i).length x) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [((D.legs i).smooth hn).continuousAt.eventually (lt_mem_nhds (hs i).2)]
      with x hx
    exact ⟨(hs i).1,hx⟩
  filter_upwards [he] with x hx
  exact phase_exact hx hf

end Polygon.Transfer.NormalForm
