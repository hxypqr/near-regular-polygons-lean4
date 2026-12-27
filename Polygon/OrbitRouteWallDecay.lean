import Polygon.OrbitRouteWall

/-! # Rapid decay of a direct pair integrated over the moving polygon -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Angular
open Cone Cone.Slab.Slice MeasureTheory Metric
open scoped ContDiff
variable {n k : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {x : Fin (k+1) → Plane} {w : Fin (k+1) → List (Fin n)}
    {i : Fin (k+1)} {p q : ℝ}

/-- Uniformity includes arbitrary, independently chosen observation times. -/
def WallDecay (hn : 3 ≤ n) (hK : Regular n K) (x : Plane) (r : ℝ) (U : Set Foci) :=
  ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
    Function.support f ⊆ closedBall x r →
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ z ∈ closedBall (0:space n) r, ∀ b ∈ U, ∀ T T' : ℝ,
      ‖∫ y in (body hn hK z).pts, timed W V f T T' h b y‖ ≤ C*h^k

namespace RouteWall

lemma norm_good {v : Plane} {b : Foci} (h : Good v b) : v ≠ 0 ∧ Good (unitDir v) b := by
  have hn : v ≠ 0 := by
    intro he
    exact h.2.2.2.2 (by rw [he,inner_zero_right])
  refine ⟨hn,h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  rw [unitDir,real_inner_smul_right]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn)) h.2.2.2.2

theorem decay {D : space n → Plane} (hc : ContinuousAt D 0)
    {b : Foci} (hg : Good (D 0) b)
    {ρ : ℝ} (hρ : 0 < ρ)
    (ht : ∀ z ∈ closedBall (0:space n) ρ, ∀ y ∈ closedBall b.1 ρ,
      ∀ u : ℝ, |u| ≤ ρ → (y + u • D z ∈ (body hn hK z).pts ↔ y ∈ (body hn hK z).pts)) :
    ∃ r : ℝ, 0 < r ∧ WallDecay hn hK b.1 r (closedBall b r) := by
  obtain ⟨hne,hg'⟩ := norm_good hg
  obtain ⟨d,hd,hh⟩ := wall_pass hg'
  obtain ⟨ε,hε,he,hproj⟩ := uniform_screen hρ b.1 hc hne
  have hu : ContinuousAt (fun z => unitDir (D z)) 0 :=
    (hc.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hc
  obtain ⟨r',hr',hU⟩ := nhds_basis_closedBall.mem_iff.mp
    (hu.tendsto (closedBall_mem_nhds _ hd))
  let r := min (d/2) (min r' ε)
  have h₁ : r ≤ d/2 := min_le_left _ _
  have h₂ : r ≤ r' := (min_le_right _ _).trans (min_le_left ..)
  have h₃ : r ≤ ε := (min_le_right _ _).trans (min_le_right ..)
  refine ⟨r,lt_min (half_pos hd) (lt_min hr' hε),?_⟩
  intro W V f hf hs k
  obtain ⟨C,hC,hc'⟩ := hh W V f hf (hs.trans (closedBall_subset_closedBall h₁)) 0 k
  refine ⟨C,hC,fun h h₀ z hz a ha T T' => ?_⟩
  have hz' := closedBall_subset_closedBall h₃ hz
  obtain ⟨hv,hp⟩ := hproj z hz'
  let B := body hn hK z
  let U := screen b.1 (D z) B
  have hm (y) (hy : y ∈ closedBall b.1 r) : y ∈ U ↔ y ∈ B.pts :=
    ht z (closedBall_subset_closedBall he hz') y
      (closedBall_subset_closedBall (h₃.trans he) hy) _
      (hp y (closedBall_subset_closedBall h₃ hy))
  rw [replace_domain (closed ..) hm W V hs,norm_timed W V f 0]
  exact hc' h h₀ a (closedBall_subset_closedBall (h₁.trans (half_lt_self hd).le) ha)
    _ (hU (closedBall_subset_closedBall h₂ hz)) (unit_norm hv).le U (closed ..) (along hv b.1 B)

end RouteWall

set_option maxHeartbeats 500000 in
theorem Sliding.wall_decay (hs : Sliding hn hK x w i p q) :
    ∃ r : ℝ, 0 < r ∧ WallDecay hn hK (x i) r (closedBall (routeFoci 0 w x i p q) r) := by
  obtain ⟨D,ε,δ,hD,hε,_,hh⟩ := hs
  have hg := ((hh 0 (mem_closedBall_self hε.le) x (mem_closedBall_self hε.le)).2
    p (mem_closedBall_self hε.le) q (mem_closedBall_self hε.le)).1
  refine RouteWall.decay (hn:=hn) (hK:=hK) (D:=D) (b:=routeFoci 0 w x i p q) hD hg hε ?_
  intro z hz y hy u hu
  change y ∈ closedBall (x i) ε at hy
  have ht := (hh z hz _ (RouteWall.update_mem (x:=x) (i:=i) hε.le hy)).1 u hu
  simpa only [Function.update_self] using ht

end Polygon.Transfer.NormalForm.Sectors
