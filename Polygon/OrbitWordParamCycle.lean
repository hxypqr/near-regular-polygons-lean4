import Polygon.OrbitWordParamInverse
import Polygon.OrbitWordParamMorse

/-! # Stationary axes and local charts for a moving circuit -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff

def cyclic (l T s : Arms m) (p : ℝ) (x : V m) :=
  cyclicPhase l T (cuts s x) (heights x) (frequency p x)

def axes (l T : Arms m) (u : ℝ) : Arms m :=
  fun j => u + ∑ i : Fin m, if i.val < j.val then T i.succ - l i.castSucc else 0

theorem axes_eq (l T : Arms m) (u : ℝ) (i : Fin m) :
    defect l T (axes l T u) i.succ = 0 := by
  have hh : i.succ-1 = i.castSucc := by rw [← Fin.coeSucc_eq_succ,add_sub_cancel_right]
  have h : (∑ j : Fin m, if j.val < i.succ.val then T j.succ - l j.castSucc else 0) =
      (∑ j : Fin m, if j.val < i.castSucc.val then T j.succ - l j.castSucc else 0) +
        (T i.succ - l i.castSucc) := by
    rw [← sub_eq_iff_eq_add',← sum_sub_distrib]
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      by_cases ht : j.val < i.val
      · simp [ht,show j.val < i.val+1 by omega]
      · simp [ht,show ¬j.val < i.val+1 by omega]
    · simp
  unfold defect
  rw [hh]
  simp only [axes,h]
  ring

variable {l s T : Arms m} {p : ℝ}

lemma scales_positive (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p) (i : Fin (m+1)) :
    0 < scales l s p i 0 := by
  rw [scales_zero hs,transverse]
  have ha := (hs i).1
  have hb := sub_pos.mpr (hs i).2
  have hc := ha.trans (hs i).2
  positivity

structure Chart (l T s : Arms m) (p : ℝ) where
  g : V m → V m
  U : Set (V m)
  inverse : Inverse (transform (scales l s p)) g
  regular : IsOpen U
  origin : 0 ∈ U
  change : ∀ (a : V m → ℂ) (h : ℝ),
    (∫ x in g '' U, phase (cyclic l T s p x/h) * a x) =
      phase ((p * ((∑ i, l i) - ∑ i, T i))/h) *
        ∫ y, phase (Q y/h) * transport g U a y

theorem chart (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p)
    (h₀ : ∀ i : Fin m, defect l T s i.succ = 0) :
    Nonempty (Chart l T s p) := by
  have hd : (fderiv ℝ (transform (scales l s p)) 0).det ≠ 0 := by
    rw [← abs_pos, transform_det (scales_smooth hs hp),abs_pos]
    exact (Finset.prod_pos (fun i _ => scales_positive hs hp i)).ne'
  obtain ⟨g,hg⟩ := inverse_exists (transform_smooth (scales_smooth hs hp)) (transform_zero _) hd
  obtain ⟨U,ho,hz,he⟩ := hg.change (P := cyclic l T s p) (morse_phase hs hp h₀)
  exact ⟨g,U,hg,ho,hz,he⟩

variable {n : ℕ} [NeZero n]

def lengths (D : Circuit n (m+1)) (x : space n) := fun i => (D.legs i).length x

theorem moving_chart (hn : 3 ≤ n) (D : Circuit n (m+1)) (T : Arms m) (u : ℝ)
    (hs : D.Cuts (axes (lengths D 0) T u)) (hp : 0 < p) :
    ∀ᶠ x in 𝓝 (0:space n),
      Nonempty (Chart (lengths D x) T (axes (lengths D x) T u) p) := by
  have hc : ContinuousAt (lengths D) 0 :=
    continuousAt_pi.mpr (fun i => ((D.legs i).smooth hn).continuousAt)
  have ha : ContinuousAt (fun l => axes l T u) (lengths D 0) := by
    rw [continuousAt_pi]
    intro i
    unfold axes
    apply Continuous.continuousAt
    exact continuous_const.add (continuous_finsetSum _ fun j _ => by
      by_cases h : j.val < i.val <;> simp only [h,↓reduceIte] <;> fun_prop)
  have he : ∀ᶠ x in 𝓝 (0:space n),
      ∀ i, axes (lengths D x) T u i ∈ Set.Ioo (0:ℝ) (lengths D x i) := by
    apply eventually_all.mpr
    intro i
    have hf := continuousAt_pi.mp (ha.comp hc) i
    exact (continuousAt_const.eventually_lt hf (hs i).1).and
      (hf.eventually_lt (continuousAt_pi.mp hc i) (hs i).2)
  filter_upwards [he] with x hx
  exact chart hx hp (axes_eq _ _ _)

def unscaled (D : Circuit n (m+1)) (s : Arms m) (η : Fin (m+1) → Bool) : ℝ :=
  (-1:ℝ)^(D.hits + ∑ i, (η i).toNat) *
    ∏ i, cone n (D.angle i (η i)) / √(s i * ((D.legs i).length 0 - s i))

theorem Chart.principal {D : Circuit n (m+1)} (C : Chart (lengths D 0) T s p)
    (hs : D.Cuts s) (hp : 0 < p) (η : Fin (m+1) → Bool)
    {a : V m → ℂ} (ha : a 0 = ↑(unscaled D s η)) :
    transport C.g C.U a 0 = ↑(D.principal s η p) := by
  rw [C.inverse.transport_zero C.origin,ha]
  have hj := morse_det hs hp
  change |(fderiv ℝ (transform (scales (lengths D 0) s p)) 0).det| = _ at hj
  rw [hj,Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  unfold unscaled Circuit.principal
  ring
end Polygon.Transfer.NormalForm
