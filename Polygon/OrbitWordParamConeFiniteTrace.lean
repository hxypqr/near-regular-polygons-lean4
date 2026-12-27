import Polygon.OrbitWordParamConeVerified

/-! # A single heat reconstruction index for every surviving route

No interchange of the short-time and reconstruction limits is made.
The reconstruction is simultaneous in every factor of a fixed route.
-/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Setup
open Real Filter Topology MeasureTheory Finset Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Charts

variable {N k r d : ℕ} [NeZero N] [NeZero r] {R : Body} {C : Cutoff}
    {B : CircuitFamily N r k} {hn : 3 ≤ N} {hR : Regular N R} {hc : Away C}
    (S : Setup hn hR hc B)

open scoped InnerProductSpace

def finiteRoute (x : space N) (h s : ℝ) (p : S.Route) (n : ℕ) : ℂ :=
  let K := domain hn hR x h s
  ∑' i, ⟪basis K i, S.finiteStages (h • s • x) h (List.ofFn p) n
    (Hexagon.Packet.Spectral.band K (adjusted B hc) h (basis K i))⟫_ℂ

lemma step_zero (z : space N) (h : ℝ) (i : Fin S.mesh.count) (n : ℕ) :
    S.finiteStep z h i n 0 = 0 := by
  have he : Recovery.heat (S.expansion z i) (S.mesh.m i) 0 = 0 := by
    funext a
    unfold Recovery.heat
    split_ifs with h
    · apply Lp.ext
      filter_upwards [h.coeFn_toLp,Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx hz
      rw [hx,Pi.zero_apply,hz,Pi.zero_apply,Recovery.integrate,map_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with y hy
      simp
    · rfl
  have hit (j k : ℕ) (t : ℝ) :
      Recovery.iterate t (Recovery.moments 0) j k = 0 := by
    induction j generalizing k with
    | zero => simp [Recovery.iterate,Recovery.moments]
    | succ j ih => simp [Recovery.iterate,ih]
  simp only [finiteStep,finitePiece,Submodule.coe_zero,he,Recovery.filtered,
    Recovery.approximate,hit,smul_zero,integral_zero,map_zero]

lemma stages_zero (z : space N) (h : ℝ) (l : List (Fin S.mesh.count)) (n : ℕ) :
    S.finiteStages z h l n 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change S.finiteStep z h i n (S.finiteStages z h l n 0) = 0
    rw [ih,S.step_zero]

theorem route_limit (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p,
      Tendsto (S.finiteRoute x h s p) atTop (𝓝 (S.sectorRoute x h s p)) := by
  filter_upwards [Cone.along_arc x S.stages_limit,self_mem_nhdsWithin] with h hh hp s hs p
  let z := h • s • x
  let K := domain hn hR x h s
  let T := Hexagon.Packet.Spectral.band K (adjusted B hc) h
  obtain ⟨m,hm⟩ := band_finite K (adjusted B hc) hp
  have he (n : ℕ) : S.finiteRoute x h s p n =
      ∑ i ∈ range m, ⟪basis K i, S.finiteStages z h (List.ofFn p) n (T (basis K i))⟫_ℂ := by
    apply tsum_eq_sum
    intro i hi
    have hi' : T (basis K i) = 0 := hm i (le_of_not_gt (mt mem_range.mpr hi))
    change ⟪basis K i, S.finiteStages z h (List.ofFn p) n (T (basis K i))⟫_ℂ = 0
    rw [hi']
    erw [S.stages_zero,inner_zero_right]
  rw [funext he,sectorRoute,bandTrace_fin K (adjusted B hc) m hm]
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.inner (hh s hs h (List.ofFn p) (T (basis K i)))

open Classical in
def finiteBlock (x : space N) (c : S.Assignment d) (i : Fin k ⊕ Fin d)
    (h s : ℝ) (n : ℕ) :=
  ∑ p with c p = i ∧ ¬ S.forbidden p, S.finiteRoute x h s p n

def reconstructed (x : space N) (c : S.Assignment d) (i : Fin k ⊕ Fin d) (h s : ℝ) :=
  limUnder atTop (S.finiteBlock x c i h s)

theorem block_limit (x : space N) (c : S.Assignment d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i,
      Tendsto (S.finiteBlock x c i h s) atTop (𝓝 (S.liveBlock x c i h s)) := by
  classical
  filter_upwards [S.route_limit x] with h hh s hs i
  exact tendsto_finsetSum _ (fun p _ => hh s hs p)

theorem block_formula (x : space N) (c : S.Assignment d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i,
      S.liveBlock x c i h s = S.reconstructed x c i h s := by
  filter_upwards [S.block_limit x c] with h hh s hs i
  exact (hh s hs i).limUnder_eq.symm

end Polygon.Transfer.NormalForm.Sectors.Setup
