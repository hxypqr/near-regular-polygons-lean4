import Polygon.HeatLocateTriple
import Polygon.HeatSampleFour

/-! # Global convex stability with three additional heat times

One admissible exponent suffices to isolate the regular reference. This
gives the same observation times for every admissible exponent, even
when the radius and stability constant have to depend on that exponent. -/
noncomputable section
namespace Polygon
open Filter Topology Set Metric
variable {n m k : ℕ} {R : Body} {b α : ℝ}

def GlobalConvexHeat (n : ℕ) (R : Body) (t : Fin m → ℝ) (α : ℝ) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ P K : Body, NGon n P → gap P R < r →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ r → heatError t P K ≤ δ → gap P K ≤ C * δ^α

def HeatExperiment (n : ℕ) (R : Body) (m : ℕ) (b : ℝ) : Prop :=
  ∃ t : Fin m → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
    ∀ α : ℝ, Exponent n α → GlobalConvexHeat n R t α

namespace HeatSample

theorem pair_in_tuple (hm : 2 ≤ m) {u : Fin m → ℝ} (hi : Function.Injective u) :
    ∃ i j, u i < u j := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  rcases lt_or_gt_of_ne (hi.ne hij) with h|h
  · exact ⟨i,j,h⟩
  · exact ⟨j,i,h⟩

theorem admissible_exponent (hn : 3 ≤ n) : ∃ α, Exponent n α := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hu : 0 < ((n:ℝ)-2)/(2*n) := div_pos (by linarith) (by positivity)
  exact ⟨min (1/(n:ℝ)) (((n:ℝ)-2)/(2*n)/2),
    lt_min (by positivity) (half_pos hu), min_le_left _ _,
    (min_le_right _ _).trans_lt (half_lt_self hu)⟩

theorem fibre_isolated (hR : Regular n R) {u : Fin m → ℝ} (ha : 0 < α)
    (hl : LocalConvexHeat n R u α) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Body, gap K R < r →
      (∀ i, heat K (u i) = heat R (u i)) → Congruent K R := by
  obtain ⟨r,C,hr,_,hl⟩ := hl
  refine ⟨r,hr,fun K hk he => ?_⟩
  have hself : gap R R = 0 := gap_zero_iff.mpr ⟨IsometryEquiv.refl _,Set.image_id _⟩
  have hz : heatError u R K ≤ 0 := by
    unfold heatError
    simp only [he,sub_self]
    exact (norm_zero : ‖(0 : Fin m → ℝ)‖ = 0).le
  have h := hl R K hR.1 (hself.trans_lt hr) hk 0 le_rfl hr.le hz
  rw [Real.zero_rpow ha.ne',mul_zero] at h
  obtain ⟨e,he'⟩ := gap_zero_iff.mp (le_antisymm h (gap_nonneg _ _))
  exact ⟨e.symm,by rw [← he'];simp [Set.image_image]⟩

theorem global_of_fibre {u : Fin m → ℝ} {v : Fin k → ℝ}
    (hsub : ∀ i, u i ∈ range v) (hk : 2 ≤ k)
    (hi : Function.Injective v) (ht : ∀ l, 0 < v l)
    (he : ∀ K : Body, (∀ l, heat K (v l) = heat R (v l)) → Congruent K R)
    (hl : LocalConvexHeat n R u α) : GlobalConvexHeat n R v α := by
  obtain ⟨r,C,hr,hC,hl⟩ := hl
  obtain ⟨i,j,hij⟩ := pair_in_tuple hk hi
  obtain ⟨ε,hε,h⟩ := locate_fibre ht hij he hr
  refine ⟨min r ε,C,lt_min hr hε,hC,fun P K hp hpr δ hd hd' hδ => ?_⟩
  have hc (l : Fin k) : |heat P (v l) - heat K (v l)| ≤ δ := by
    rw [← Real.norm_eq_abs]
    exact (pi_norm_le_iff_of_nonneg hd).mp hδ l
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hpr
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hd'
  apply hl P K hp h₁ (h P K h₂ fun l => (hc l).trans h₄) δ hd h₃
  apply (pi_norm_le_iff_of_nonneg hd).mpr
  intro l
  obtain ⟨j,hj⟩ := hsub l
  rw [Real.norm_eq_abs,← hj]
  exact hc j

theorem ThreeLimit.globalize (H : ThreeLimit R) (hn : 3 ≤ n) (hR : Regular n R)
    {u : Fin m → ℝ} (hm : 2 ≤ m) (hi : Function.Injective u)
    (ht : ∀ i, u i ∈ Ioo 0 b) (hl : ∀ α, Exponent n α → LocalConvexHeat n R u α) :
    ∃ v : Fin (m+3) → ℝ, Function.Injective v ∧ (∀ i, v i ∈ Ioo 0 b) ∧
      (∀ i, u i ∈ range v) ∧ ∀ α, Exponent n α → GlobalConvexHeat n R v α := by
  obtain ⟨α,hα⟩ := admissible_exponent hn
  obtain ⟨r,hr,hf⟩ := fibre_isolated hR hα.1 (hl α hα)
  obtain ⟨i,j,hij⟩ := pair_in_tuple hm hi
  obtain ⟨v,hv,hpos,hsub,hnear⟩ := H.append hi ht hij hr
  refine ⟨v,hv,hpos,hsub,fun β hβ => global_of_fibre hsub (by omega) hv
    (fun l => (hpos l).1) ?_ (hl β hβ)⟩
  intro K he
  apply hf K (hnear K he)
  intro l
  obtain ⟨j,hj⟩ := hsub l
  rw [← hj]
  exact he j

theorem ThreeLimit.experiment [NeZero n] (H : ThreeLimit R) (hn : 3 ≤ n)
    (hR : Regular n R) (hb : 0 < b) {t : Fin m → ℝ} (hi : Function.Injective t)
    (ht : ∀ i, t i ∈ Ioo 0 b) (hd : Detects (Dihedral.invariants hn)
      ((Tail.marked_estimates hn hR).marked.fullRow (Dihedral.invariants hn) ∘ t)) :
    HeatExperiment n R (m+7) b := by
  obtain ⟨u,hu,hpos,_,hl⟩ := augment_heat hn hR hb hi ht hd
  obtain ⟨v,hv,hv',_,hg⟩ := H.globalize hn hR (by omega) hu hpos hl
  exact ⟨v,hv,hv',hg⟩

end HeatSample
end Polygon
