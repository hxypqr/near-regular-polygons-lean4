import Polygon.OrbitWordParamConeRegion
import Polygon.OrbitHexWaveSpaceTime

/-! # Exact deletion of separated consecutive masks in the unbounded sector formula -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Setup
open Real Filter Topology MeasureTheory Finset Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Charts

variable {N k r d : ℕ} [NeZero N] [NeZero r] {R : Body} {C : Cutoff}
    {B : CircuitFamily N r k} {hn : 3 ≤ N} {hR : Regular N R} {hc : Away C}
    (S : Setup hn hR hc B)

def waveStep (z : space N) (h : ℝ) (i : Fin S.mesh.count) :=
  restrictTo (body hn hR z) (S.piece z h i)

lemma restrict_mask (K : Body) (T : Operators (Mass K)) (m : FilterMask) :
    restrictTo K (padded K T * m.multiplier) = T * m.op K := by
  ext1 v
  change (closed K).orthogonalProjectionOnto ((T (m.op K v)).val) = T (m.op K v)
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

theorem actual_steps :
    ∀ᶠ z in 𝓝 (0 : space N), ∀ h i,
      S.waveStep z h i = travel (body hn hR z) S.surrounds.away h S.radius S.time *
        (S.mesh.m i).op (body hn hR z) := by
  filter_upwards [S.piece_actual] with z hz h i
  rw [waveStep,hz h i,restrict_mask]

lemma compress_sum (z : space N) (h : ℝ) :
    restrictTo (body hn hR z) (S.sumWaves z h) = ∑ i, S.waveStep z h i := by
  ext1 v
  simp only [waveStep,sumWaves,restrictTo,ContinuousLinearMap.comp_apply,_root_.sum_apply,map_sum]

def stages (z : space N) (h : ℝ) (p : S.Route) :=
  ((List.ofFn p).map (S.waveStep z h)).prod

def sectorRoute (x : space N) (h s : ℝ) (p : S.Route) :=
  bandTrace (domain hn hR x h s) (adjusted B hc) h (S.stages (h • s • x) h p)

theorem sector_routes (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      S.sectorTrace x h s = ∑ p, S.sectorRoute x h s p := by
  filter_upwards [Cone.along_arc x S.exact_windows,self_mem_nhdsWithin] with h ha hh s hs
  let K := body hn hR (h • s • x)
  have h₀ : restrictTo K (S.sumWaves (h • s • x) h ^ S.steps) =
      (restrictTo K (S.sumWaves (h • s • x) h)) ^ S.steps := by
    rw [ha s hs h,restrict_power]
    have he (T : Operators (Mass K)) : restrictTo K (padded K T) = T := by
      simpa only [pow_one] using restrict_power K T 1
    rw [he]
  change bandTrace K (adjusted B hc) h (restrictTo K (S.sumWaves (h • s • x) h ^ S.steps)) = _
  rw [h₀,S.compress_sum,ordered_expansion]
  simp only [sectorRoute,stages,List.map_ofFn,Function.comp_def]
  exact bandTrace_sum K (adjusted B hc) hh univ
    (fun p : S.Route => (List.ofFn (fun i => S.waveStep (h • s • x) h (p i))).prod)

def forbidden (p : S.Route) : Prop :=
  ∃ (u v : List (Fin S.mesh.count)) (i j : Fin S.mesh.count),
    List.ofFn p = u ++ i :: j :: v ∧
      Hexagon.Packet.Spectral.Gap (S.mesh.m i) (S.mesh.m j) (|S.time| + S.radius)

lemma forbidden_zero :
    ∀ᶠ z in 𝓝 (0:space N), ∀ h p, S.forbidden p → S.stages z h p = 0 := by
  filter_upwards [S.actual_steps] with z hz h p hp
  obtain ⟨u,v,i,j,he,hg⟩ := hp
  rw [stages,he,List.map_append,List.prod_append,List.map_cons,List.map_cons,
    List.prod_cons,List.prod_cons,hz h i,hz h j]
  unfold travel
  rw [← mul_assoc _ _ (List.map (S.waveStep z h) v).prod,
    mul_assoc _ ((S.mesh.m i).op _),← mul_assoc ((S.mesh.m i).op _),
    hg.localCos_zero _ S.surrounds.away h le_rfl,mul_zero,zero_mul,mul_zero]

open Classical in
def liveBlock (x : space N) (c : S.Assignment d) (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  ∑ p with c p = i ∧ ¬ S.forbidden p, S.sectorRoute x h s p

theorem live_split (x : space N) (c : S.Assignment d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      S.sectorTrace x h s =
        (∑ i, S.liveBlock x c (.inl i) h s) + ∑ i, S.liveBlock x c (.inr i) h s := by
  classical
  filter_upwards [S.sector_routes x,Cone.along_arc x S.forbidden_zero] with h hf hg s hs
  have he := Finset.sum_fiberwise (Finset.univ.filter (fun p => ¬ S.forbidden p))
    c (S.sectorRoute x h s)
  rw [Fintype.sum_sum_type] at he
  rw [hf s hs]
  refine Eq.trans ?_ (show (∑ p with ¬S.forbidden p, S.sectorRoute x h s p) = _ from ?_)
  · symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp he
    have hb : S.forbidden p := by
      by_contra hn
      exact he (Finset.mem_filter.mpr ⟨hp,hn⟩)
    rw [sectorRoute,hg s hs h p hb]
    change bandTrace (body hn hR (h • s • x)) (adjusted B hc) h 0 = 0
    simp [bandTrace,Hexagon.Packet.Strict.trace]
  simpa only [liveBlock,Finset.filter_filter,and_comm] using he.symm


theorem support_ball (H : S.mesh.Smooth) (i : Fin S.mesh.count)
    {x : Plane} (hx : (S.mesh.m i).f x ≠ 0) : dist x (S.mesh.c i) ≤ S.radius := by
  by_contra! hb
  have hu : {y | ¬ (S.radius < dist y (S.mesh.c i) → (S.mesh.m i).f y = 0)} ∈ 𝓝 x := by
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds hb),(H.smooth i).continuous.continuousAt.eventually
        (isClosed_singleton.isOpen_compl.mem_nhds (show (S.mesh.m i).f x ∈ ({0}:Set ℂ)ᶜ from hx))] with y hy hz
    exact fun he => hz (he hy)
  exact (Measure.measure_pos_of_mem_nhds volume hu).ne' (ae_iff.mp (S.maskBall i))

lemma gap_of_centers (H : S.mesh.Smooth) {i j : Fin S.mesh.count}
    (h : |S.time| + 3*S.radius ≤ dist (S.mesh.c j) (S.mesh.c i)) :
    Hexagon.Packet.Spectral.Gap (S.mesh.m i) (S.mesh.m j) (|S.time|+S.radius) := by
  intro x y hx hy
  have h₁ := S.support_ball H i hx
  have h₂ := S.support_ball H j hy
  rw [dist_comm] at h₂
  linarith [dist_triangle (S.mesh.c j) y (S.mesh.c i),dist_triangle y x (S.mesh.c i)]

end Polygon.Transfer.NormalForm.Sectors.Setup
