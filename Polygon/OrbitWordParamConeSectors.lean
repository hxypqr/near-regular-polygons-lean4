import Polygon.OrbitHexWavePatchChain
import Polygon.TailArcPerimeterHull

/-! # Fixed labels for capped moving sectors in any regular polygon of order at least five -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Tail.Fan Tail.Fan.OrientedHull OrbitMark OrbitFactor Selection Set Filter Topology Metric
open Hexagon.Packet.Spectral
open scoped Classical

variable {N : ℕ} [NeZero N]

abbrev disjointEdges (i j : Fin N) : Prop :=
  ∀ k : Fin N, k = i ∨ k = i+1 → k ≠ j ∧ k ≠ j+1

private lemma remote {i j : Fin N} (h : ¬ (j = i-1 ∨ j = i ∨ j = i+1)) :
    disjointEdges i j := by
  rintro k (rfl|rfl)
  · exact ⟨fun he => h (.inr (.inl he.symm)),fun he => h (.inl (eq_sub_iff_add_eq.mpr he.symm))⟩
  · exact ⟨fun he => h (.inr (.inr he.symm)),fun he => h (.inr (.inl (add_right_cancel he).symm))⟩

private lemma distant (hN : 5 ≤ N) (i : Fin N) : disjointEdges (i-1) (i+1) := by
  have h₁ : (1 : Fin N).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N)]
  have h₂ : ((1 : Fin N)+1).val = 2 := by
    rw [Fin.val_add,h₁,Nat.mod_eq_of_lt (by omega : 1+1 < N)]
  have h₃ : ((1 : Fin N)+1+1).val = 3 := by
    rw [Fin.val_add,h₁,h₂,Nat.mod_eq_of_lt (by omega : 2+1 < N)]
  have h₁ : (1 : Fin N) ≠ 0 := by intro e; rw [e,Fin.val_zero] at h₁; contradiction
  have h₂ : (1 : Fin N)+1 ≠ 0 := by intro e; rw [e,Fin.val_zero] at h₂; contradiction
  have h₃ : (1 : Fin N)+1+1 ≠ 0 := by intro e; rw [e,Fin.val_zero] at h₃; contradiction
  rintro k (rfl|rfl)
  · constructor
    · intro e
      apply h₂
      apply add_left_cancel (a:=i)
      rw [add_zero,← add_assoc,← e,sub_add_cancel]
    · intro e
      apply h₃
      apply add_left_cancel (a:=i)
      rw [add_zero,← add_assoc,← add_assoc,← e,sub_add_cancel]
  rw [sub_add_cancel]
  constructor
  · exact fun e => h₁ (add_left_cancel (show i+1=i+0 by rw [← e,add_zero]))
  exact fun e => h₂ (add_left_cancel (show i+(1+1)=i+0 by rw [← add_assoc,← e,add_zero]))

lemma active_pair (hN : 5 ≤ N) (A : Fin N → Prop)
    (ha : ∀ i j, disjointEdges i j → A i → A j → False) :
    ∃ i : Fin N, ∀ j, A j → j = i ∨ j = i+1 := by
  by_cases hu : ∃ i, A i
  · obtain ⟨i,hi⟩ := hu
    have near : ∀ j, A j → j = i-1 ∨ j = i ∨ j = i+1 :=
      fun j hj => Classical.byContradiction fun h => ha i j (remote h) hi hj
    by_cases hl : A (i-1)
    · refine ⟨i-1,fun j hj => ?_⟩
      rcases near j hj with h|h|h
      · exact Or.inl h
      · exact Or.inr (by rw [h,sub_add_cancel])
      subst j
      exact (ha (i-1) (i+1) (distant hN i) hl hj).elim
    refine ⟨i,fun j hj => (near j hj).resolve_left ?_⟩
    exact fun he => hl (he ▸ hj)
  exact ⟨0,fun j hj => (hu ⟨j,hj⟩).elim⟩

abbrev Variation (N : ℕ) [NeZero N] := space N × Plane × Plane

lemma line_cont (hn : 3 ≤ N) (i k : Fin N) (f : Variation N → Plane) (hf : Continuous f) :
    ContinuousAt (fun a : Variation N =>
      line (displaced a.1) i (displaced a.1 k + f a)) 0 := by
  have hn : Selection.wedge (displaced (0 : space N) i) (displaced 0 (i+1)) ≠ 0 :=
    ((oriented hn).self_of_nhds i).ne'
  simp only [line,LinearMap.coe_mk,AddHom.coe_mk]
  refine ContinuousAt.div ?_ ?_ ?_
  · unfold Selection.wedge displaced
    fun_prop
  · unfold Selection.wedge displaced
    fun_prop
  · exact hn

lemma vertex_shift (hn : 3 ≤ N) :
    ∀ᶠ a : Variation N in 𝓝 0, ∀ i j k : Fin N, disjointEdges i j →
      line (displaced a.1) i (displaced a.1 k + a.2.1) +
        line (displaced a.1) j (displaced a.1 k + a.2.2) < 2 := by
  have hv := (oriented_hulls hn).self_of_nhds
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => ?_
  by_cases hd : disjointEdges i j
  · have hc := (line_cont hn i k (fun a => a.2.1) (by fun_prop)).add
      (line_cont hn j k (fun a => a.2.2) (by fun_prop))
    have h : line (displaced (0 : space N)) i (displaced 0 k + 0) +
        line (displaced 0) j (displaced 0 k + 0) < 2 := by
      rw [add_zero]
      by_cases h : k = i ∨ k = i+1
      · obtain ⟨h₁,h₂⟩ := hd k h
        linarith [hv.bound i k,hv.off j k h₁ h₂]
      push Not at h
      linarith [hv.bound j k,hv.off i k h.1 h.2]
    exact (hc.eventually (gt_mem_nhds h)).mono fun _ ha _ => ha
  exact Eventually.of_forall fun _ h => (hd h).elim

variable {v : Fin N → Plane} {r : ℝ}

def Separated (v : Fin N → Plane) (r : ℝ) : Prop :=
  ∀ z w : Plane, ‖z‖ < r → ‖w‖ < r → ∀ i j k : Fin N, disjointEdges i j →
    line v i (v k + z) + line v j (v k + w) < 2

theorem separated_uniform (hn : 3 ≤ N) : ∃ r : ℝ, 0 < r ∧
    ∀ᶠ p in 𝓝 (0 : space N), Separated (displaced p) r := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp (vertex_shift hn)
  refine ⟨r,hr,?_⟩
  filter_upwards [ball_mem_nhds (0 : space N) hr] with p hp z w hz hw
  apply he (p,z,w)
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
  exact ⟨mem_ball.mp hp,by simpa using hz,by simpa using hw⟩

theorem Separated.hull (h : Separated v r) {x : Plane} (hx : x ∈ convexHull ℝ (range v))
    {i j : Fin N} (hd : disjointEdges i j) {y z : Plane}
    (hy : dist y x < r) (hz : dist z x < r) :
    line v i y + line v j z < 2 := by
  let L := line v i + line v j
  let u := y-x
  let w := z-x
  let a := 2 - line v i u - line v j w
  have he : range v ⊆ {p | L p < a} := by
    rintro _ ⟨k,rfl⟩
    have ht := h u w (by rwa [dist_eq_norm] at hy) (by rwa [dist_eq_norm] at hz) i j k hd
    rw [map_add,map_add] at ht
    change line v i (v k) + line v j (v k) < 2 - line v i u - line v j w
    linarith
  have ht := convexHull_min he (convex_halfSpace_lt L.isLinear a) hx
  change line v i x + line v j x < 2 - line v i (y-x) - line v j (z-x) at ht
  rw [map_sub,map_sub] at ht
  linarith

def corner (v : Fin N → Plane) (i : Fin N) (c : Plane) (R : ℝ) : Set Plane :=
  closedBall c R ∩ ({y | line v i y ≤ 1} ∩ {y | line v (i+1) y ≤ 1})

theorem corner_compact (v : Fin N → Plane) (i : Fin N) (c : Plane) (R : ℝ) :
    IsCompact (corner v i c R) :=
  (isCompact_closedBall c R).inter_right
    ((isClosed_le (line v i).continuous_of_finiteDimensional continuous_const).inter
      (isClosed_le (line v (i+1)).continuous_of_finiteDimensional continuous_const))

theorem corner_convex (v : Fin N → Plane) (i : Fin N) (c : Plane) (R : ℝ) :
    Convex ℝ (corner v i c R) :=
  (convex_closedBall c R).inter ((convex_halfSpace_le (line v i).isLinear 1).inter
    (convex_halfSpace_le (line v (i+1)).isLinear 1))

end Polygon.Transfer.NormalForm.Sectors
