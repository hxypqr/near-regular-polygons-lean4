import Polygon.OrbitRouteFinite
import Polygon.OrbitShearPathIso

/-! # Isolating bounded travel times on a common marked neighborhood -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Filter Topology Real OrbitMark
variable {n : ℕ} [NeZero n] {K : Body} {x : space n}

omit [NeZero n] in
theorem finite_gap {α : Type} {s : Set α} (hs : s.Finite) (f : α → space n → ℝ)
    (hf : ∀ i, ContinuousAt (f i) 0) (L : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ x in 𝓝 (0 : space n), ∀ i ∈ s,
      |f i x - L| < δ → f i 0 = L := by
  classical
  suffices h : ∀ u : Finset α, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ x in 𝓝 (0 : space n), ∀ i ∈ u, |f i x - L| < δ → f i 0 = L by
    simpa using h hs.toFinset
  intro u
  induction u using Finset.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
  | @insert a u ha ih =>
    obtain ⟨r,hr,hr',hu⟩ := ih
    by_cases he : f a 0 = L
    · refine ⟨r,hr,hr',?_⟩
      filter_upwards [hu] with x hx i hi hi'
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact he
      · exact hx i hi hi'
    have hd := abs_pos.mpr (sub_ne_zero.mpr he)
    have hh : ∀ᶠ x in 𝓝 (0 : space n), |f a 0 - L| / 2 < |f a x - L| :=
      ((hf a).sub continuousAt_const).abs.eventually (lt_mem_nhds (half_lt_self hd))
    refine ⟨min r (|f a 0-L|/2),lt_min hr (half_pos hd),(min_le_left _ _).trans hr',?_⟩
    filter_upwards [hu,hh] with x hx hx' i hi hi'
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (hx'.not_ge (hi'.le.trans (min_le_right ..))).elim
    · exact hx i hi (hi'.trans_le (min_le_left ..))

lemma continuous_road (hn : 3 ≤ n) (l : List (Leg n)) :
    ContinuousAt (fun x => road x l) 0 := by
  induction l with
  | nil => exact continuousAt_const
  | cons q l ih => exact (q.smooth hn).continuousAt.add ih

theorem chain_gap (hn : 5 ≤ n) (hK : Regular n K) (L : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ x in 𝓝 (0 : space n), ∀ l : List (Leg n),
      (∀ M ∈ l, Trajectory (OrbitFactor.body (by omega) hK x) M x) →
      |road x l - L| < δ → l ∈ chains n (L+1) ∧ road 0 l = L := by
  obtain ⟨δ,hδ,h₁,hu⟩ := finite_gap (finite_chains n (L+1)) (fun l x => road x l)
    (continuous_road (by omega)) L
  refine ⟨δ,hδ,h₁,?_⟩
  filter_upwards [hu,near_tables hn hK] with x hx H l hl h
  have ht : l ∈ chains n (L+1) := H.chain hl (by linarith [(abs_lt.mp h).2])
  exact ⟨ht,hx _ ht h⟩

/-- Half the displacement of the origin in the doubled word, defined
also when the word itself has ceased to give a closed billiard. -/
def doubled (w : List (Fin n)) (x : space n) := ‖Path.iso x (w ++ w) 0‖ / 2

lemma continuous_doubled (hn : 3 ≤ n) (w : List (Fin n)) :
    ContinuousAt (doubled w) 0 :=
  (Path.smooth hn (w ++ w) 0).continuousAt.norm.div_const 2

lemma doubled_square (hn : 3 ≤ n) (w : List (Fin n)) :
    (doubled w 0)^2 ∈ Unfolding.ground n := by
  rw [doubled,div_pow,Path.iso_base]
  exact (Unfolding.ground n).div_mem
    ((develop_mem hn (w ++ w) (Point.origin n)).square hn) (by norm_num)

lemma closed_length {w : List (Fin n)} {p : Plane}
    (hne : Path.iso x w p ≠ p)
    (h : Path.iso x w (Path.iso x w p) - Path.iso x w p = Path.iso x w p - p) :
    doubled w x = dist (Path.iso x w p) p := by
  rw [doubled,Path.iso_append]
  change ‖Path.iso x w (Path.iso x w 0)‖ / 2 = _
  rw [twice_translate (Path.iso x w) p (sub_ne_zero.mpr hne) h,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),dist_eq_norm]
  ring

end Polygon.Transfer.Shear.Billiard
