import Polygon.OrbitEscapeFilter
import Polygon.OrbitUnfoldField
import Polygon.OrbitRouteTangency

/-! # Two-sided admissible variations commute with unfolding

A moving sample on an open side has zero normal speed. Along every
admissible variation the mirror therefore fixes the sample near zero.
The two incident lengths agree separately after relabelling the sheets. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard CornerPlan Mesh
open scoped Classical ContDiff Fin.CommRing
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J U : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

lemma Walls.fixed (W : Walls Y S w X J m) (U : Finset (Fin (S.degree+1))) (j) :
    Seam.move 0 m U j (X j) = X j := by
  rw [Seam.move]
  split
  · cases h : m j with
    | none => rfl
    | some i => exact reflect_fixed (W.hit _ _ h)
  rfl

lemma Walls.fixed_variation (W : Walls Y S w X J m) (U : Finset (Fin (S.degree+1))) (j)
    {d : Plane} (hd : ∀ᶠ u : ℝ in 𝓝 0, X j + u • d ∈ R.pts) :
    ∀ᶠ u : ℝ in 𝓝 0, Seam.move 0 m U j (X j + u • d) = X j + u • d := by
  by_cases hj : j ∈ U
  · simp only [Seam.move,if_pos hj]
    cases h : m j with
    | none => exact Eventually.of_forall fun _ => rfl
    | some i =>
      have H := (Billiard.nearby hn hR).self_of_nhds
      rw [regular_zero hn hR] at H
      have he := W.hit _ _ h
      have ha := H.hit_eq he
      have hv := two_sided H ha hd
      have ht : Tendsto (fun u : ℝ => X j + u • d) (𝓝 0) (𝓝 (X j)) := by
        simpa using (show ContinuousAt (fun u : ℝ => X j + u • d) 0 by fun_prop).tendsto
      have hne (a : Fin n) : X j ≠ point a 0 :=
        fun e => disjoint_left.mp (H.no_vertex i) he (e.symm ▸ H.vertex a)
      filter_upwards [hd,ht.eventually (eventually_ne_nhds (hne i)),
        ht.eventually (eventually_ne_nhds (hne (i+1)))] with u hu hu₁ hu₂
      have hf : Billiard.face 0 i (X j + u • d) = 1 := by
        simp only [map_add,map_smul,hv,ha,smul_zero,add_zero]
      exact reflect_fixed (((H.active hu hf).resolve_left hu₁).resolve_left hu₂)
  simp only [Seam.move,if_neg hj]
  exact Eventually.of_forall fun _ => rfl

namespace Change


variable (A : Change Y S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) m U) (W : Walls Y S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) m)

lemma relabel (hl : l ∈ (sheets (Y.A.edge ∘ w) (elapsed P S) X)) : A.label l ∈ (sheets (Y.A.edge ∘ w) (elapsed P S) X) := A.bijection.mapsTo hl

include W in
lemma broken_eq (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X) (j) (p : Plane) (hp : Seam.move 0 m U j p = p) :
    broken ((CornerPlan.plan _ _ _ (A.relabel hl)).before j) ((CornerPlan.plan _ _ _ (A.relabel hl)).after j) p =
    broken ((CornerPlan.plan _ _ _ hl).before j) ((CornerPlan.plan _ _ _ hl).after j) p := by
  rw [broken,broken]
  apply congrArg₂ (· + ·)
  · simp only [CornerPlan.before,CornerPlan.plan,Finset.mem_compl]
    by_cases hj : j ∈ (directSet (Y.A.edge ∘ w) (elapsed P S) X)
    · rw [if_neg (not_not.mpr hj),if_neg (not_not.mpr hj),
        dist_eq_norm,reverse_length,← dist_eq_norm,
        dist_eq_norm p,reverse_length,← dist_eq_norm]
      have he := A.trail_eq j hj _ (direct hl j hj) 0 (X (previous j)) p
      rw [W.fixed U,hp] at he
      exact he
    rw [if_pos hj,if_pos hj]
  simp only [CornerPlan.after,CornerPlan.plan,Finset.mem_compl]
  by_cases hj : j+1 ∈ (directSet (Y.A.edge ∘ w) (elapsed P S) X)
  · rw [if_neg (not_not.mpr hj),if_neg (not_not.mpr hj),dist_comm p,dist_comm p]
    have he := A.trail_eq (j+1) hj _ (direct hl _ hj) 0 p (X (j+1))
    rw [previous_sub,add_sub_cancel_right,W.fixed U,hp] at he
    exact he
  rw [if_pos hj,if_pos hj]

include W in
theorem varies_iff (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X) :
    (CornerPlan.plan _ _ _ (A.relabel hl)).Varies R ↔
    (CornerPlan.plan _ _ _ hl).Varies R := by
  apply exists_congr
  intro j
  apply exists_congr
  intro d
  refine and_congr_right fun hd => ?_
  let B := CornerPlan.plan _ _ _ (A.relabel hl)
  let B' := CornerPlan.plan _ _ _ hl
  have he : (fun u : ℝ => broken (B.before j) (B.after j) (X j + u • d)) =ᶠ[𝓝 0]
      fun u : ℝ => broken (B'.before j) (B'.after j) (X j + u • d) := by
    filter_upwards [W.fixed_variation U j hd] with u hu using A.broken_eq W hl j _ hu
  exact iff_of_eq (congrArg (· ≠ 0) he.deriv_eq)

include W in
theorem rest_bijection :
    let kept := ((sheets (Y.A.edge ∘ w) (elapsed P S) X)).filter (Mobile.atRest (P:=P) S (Y.A.edge ∘ w) X)
    Set.BijOn A.label kept kept := by
  intro kept
  have hi : Function.Injective A.label := fun a b hab =>
    funext fun j => (A.perm j).injective (congrFun hab j)
  have hm : Set.MapsTo A.label kept kept := by
    intro a ha
    obtain ⟨hh,hr⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨A.relabel hh,fun _ hv => hr hh ((A.varies_iff W hh).mp hv)⟩
  have he : kept.image A.label = kept := by
    apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_of_injective kept hi).ge
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact hm hv
  refine ⟨hm,hi.injOn,?_⟩
  intro u hu
  exact Finset.mem_image.mp (he.symm ▸ (show u ∈ kept from hu) : u ∈ kept.image A.label)


end Change
end Polygon.Transfer.NormalForm.Sectors.Unfold
