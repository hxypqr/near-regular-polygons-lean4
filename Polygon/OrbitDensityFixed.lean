import Polygon.OrbitDensityUniform

/-! # One stationary chart and one compact locality before the direction is chosen -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing ContDiff
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
open Longitudinal CornerPlan MeasureTheory Hexagon.Packet CornerRate
namespace CornerPlan

namespace Join
variable (J : G.Join)

set_option maxHeartbeats 1800000 in
theorem stationary_all (H : G.Located R) (hn : 3 ≤ n) (hc : G.cuts.Nonempty)
    {p : Samples k} (hp : ∀ i, 0 < p i) :
    let F := frame X G.entering H.unit
    let m := G.cuts.card
    ∃ (b : Samples k) (D : Longitudinal.Chart k (CycleSpace k)),
      (∀ i, b i ^ 2 = 1) ∧ G.Patch b 0 p F D ∧
      ∃ K : Set (Variables k), IsCompact K ∧ K ∈ 𝓝 ((0,p),0) ∧ K ⊆ D.g '' D.U ∧
      ∀ x : space n, ∃ δ : ℝ, 0 < δ ∧
      ∀ (a : ℝ × ℝ → CycleSpace k → ℂ),
      (∀ q ∈ slab δ, ∀ v, ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × Variables k => a z.1 (F z.2)) (q,v)) →
      (∀ q ∈ slab δ, tsupport (a q ∘ F) ⊆ K) →
      Rate ((m:ℝ)/2) (fun h s =>
        physicalMass k G.cutsᶜ.card (J.phaseAt (h • s • x)) (a (h,s)) h -
        mainTerm m (J.coefficient b F x a s) h) := by
  intro F m
  obtain ⟨b,D,hb,hd,he⟩ := J.patch H hc hp
  obtain ⟨O,ho,hv,hal⟩ := J.all_along H hn p
  have hg := J.all_axis_derivatives H hn p
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem (ho.mem_nhds hv) hd.cover)
      (inter_mem (hd.isOpen.mem_nhds hd.mem) hg))
  let v₀ : Variables k := ((0,p),0)
  have hk := isCompact_closedBall v₀ r
  have hm : G.cutsᶜ.card + m = k+1 := by
    rw [add_comm]
    exact (Finset.card_add_card_compl _).trans (Fintype.card_fin _)
  refine ⟨b,D,hb,hd,_,hk,Metric.closedBall_mem_nhds _ hr,
    fun _ h => (hr' h).1.2,fun x => ?_⟩
  let φ := fun q : ℝ × ℝ => J.phaseAt (q.1 • q.2 • x)
  have heq : ∀ s, φ (0,s) = J.phaseAt 0 := by simp [φ]
  obtain ⟨δ,hδ,ha'⟩ := hal x
  refine ⟨δ,hδ,fun a ha hs => ?_⟩
  obtain ⟨C,hC⟩ := hd.frozen hδ ha' heq he ho hk (fun _ h => (hr' h).1.1)
    (fun _ h => (hr' h).1.2) a ha hs
  have hterm (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
      mainTerm m (G.readout b F D.U (firstAmplitude F φ a s)) t =
        mainTerm m (J.coefficient b F x a s) t := by
    have hq : (0,s) ∈ slab δ := slab_small hδ ⟨⟨le_rfl,(half_pos hδ).le⟩,hs'⟩
    unfold mainTerm
    congr 2
    apply integral_congr_ae
    filter_upwards with y
    by_cases hn : a (0,s) (F (axis k y)) = 0
    · by_cases hu : axis k y ∈ D.U <;>
        simp [readout,firstAmplitude,coefficient,hu,hn]
    obtain ⟨hu,hd'⟩ := (hr' (hs (0,s) hq (subset_tsupport _ hn))).2
    have h' : fderiv ℝ (liftPhase F φ) (0,s,axis k y) (1,0) =
        s * y.2 * J.variation (fun _ => 1) x := hd' y rfl x s
    simp only [readout,indicator_of_mem hu,firstAmplitude,MeasurableEquiv.symm_apply_apply,
      h',coefficient]
    rfl
  refine ⟨C,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hδ))]
    with t (ht' : 0 < t) ht'' s hs'
  rw [← hterm s hs' t,← at_reference]
  exact hC t ⟨ht',le_of_lt ht''⟩ s hs' _ _ hm

end Join
end CornerPlan
end Polygon.Transfer.NormalForm.Sectors
