import Polygon.OrbitHexWaveSommerfeldFamily
import Polygon.OrbitHexWaveSommerfeldSlabPair
import Polygon.OrbitWordParamConeSlab

/-! An all-orders finite decomposition over reachable closed paths.
Each trace is absolutely convergent, independent of the spatial basis
and bounded by a uniform multiple of h⁻². -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer NormalForm.Cone OrbitMark OrbitFactor Window
open scoped InnerProductSpace ContDiff

variable {B : Body} {C : Cutoff}

/-- A single partition and time mesh work for every marked direction,
every error exponent, and every orthonormal basis of the ambient plane. -/
theorem slab_reduction (hn : 3 ≤ 6) (hR : Regular 6 B)
    (hc : Away C) {L : ℝ} (hL : 0 < L) :
    ∃ (D : Cutoff) (_H : Surrounds D C) (ρ δ t : ℝ) (n : ℕ) (A : Layout),
      0 < ρ ∧ 0 < δ ∧ δ ≤ ρ ∧ 0 < t ∧ t < ρ ∧ 4 ≤ n ∧ (n:ℝ)*t+t = L ∧ (∀ i, (A.m i).InBall (A.c i) ρ) ∧
      (∀ i, ContDiff ℝ ∞ (A.m i).f ∧ HasCompactSupport (A.m i).f) ∧
      (∀ i x, ∃ y ∈ Set.Icc (0:ℝ) 1, (A.m i).f x = ↑y) ∧
      (∃ W : Slab, W.Captures t ∧ t-δ < W.lo ∧ W.hi < t+δ) ∧
      ∀ W : Slab, W.Captures t → W.hi < t+δ → ∀ x : space 6, ∃ P : ℝ, 0 ≤ P ∧ ∀ k : ℕ, ∃ M : ℝ,
        ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
          (∀ w, TraceBound (A.route (h • s • x) W C D h t n w) (P/h^2)) ∧
          ∀ (ι : Type) (b : HilbertBasis ι ℂ Ambient),
            ‖raw hn hR C L h (s • x) -
              ∑ w ∈ Window.paths A.m t n, spatialTrace b (A.route (h • s • x) W C D h t n w)‖ ≤ M*h^k := by
  obtain ⟨D,H⟩ := surrounds hc
  obtain ⟨ρ,hρ,A,hsm,hv,hP⟩ := NormalForm.Sectors.smooth_hexagon hn hR
  obtain ⟨n,hn'⟩ := exists_nat_gt (max (L/ρ) 4)
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hn'
  have hn₄ : 4 ≤ n := by exact_mod_cast hu.le
  let t := L / ((n:ℝ)+1)
  have ht₀ : 0 < t := by unfold t; positivity
  have ht : t < ρ := by
    unfold t
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hρ).mp (by linarith)
  have he : (n:ℝ)*t+t = L := by
    rw [← add_one_mul]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨δ,hδ,hle,hlink,_⟩ := A.tolerance (fun i => (hsm i).2) hρ t
  refine ⟨D,H,ρ,δ,t,n,A,hρ,hδ,hle,ht₀,ht,hn₄,he,hP.self_of_nhds.1,hsm,hv,?_,
    fun W hW hHi x => ?_⟩
  · obtain ⟨V,_,_,hl',hu',hV⟩ := Slab.localize ht₀ ht₀ hδ
    exact ⟨V,hV.self_of_nhds,hl',hu'⟩
  have hw : W.hi < 2*ρ := by linarith
  have hgap : W.hi < |t|+δ := by rwa [abs_of_pos ht₀]
  obtain ⟨σ,hσ,hK⟩ := uniform_slope hn hR x
  obtain ⟨P,hP₀,hb⟩ := smooth_fourth W H.away hσ
  let Z := (Window.cap W H.away ^ (n-4) * Window.cap W hc)^2
  refine ⟨(P+Z*P)/2,by unfold Z; positivity,fun k => ?_⟩
  obtain ⟨M,hM⟩ := Window.slab_rapid hn hR hc H hW x L hn₄ he k
  refine ⟨M,?_⟩
  filter_upwards [NormalForm.Cone.along_arc x hP,
    NormalForm.Cone.along_arc x (normal_data hn hR),hM,self_mem_nhdsWithin,hK,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with h hp hN hm hh hK' hsmall s hs
  change 0 < h at hh
  have hd := hb _ (hK' s hs) h t hh hsmall.le
  have hf : Family (moving hn hR x h s) A.m W h t
      (fun C => A.slab (h • s • x) W C h t) :=
    ⟨(hp s hs).2.1,fun {_} hC i => (hp s hs).slab_eq (hN s hs) hw hC hh t i⟩
  refine ⟨hf.slab_bound hc H.away hn₄ hd,fun ι b => ?_⟩
  unfold Layout.route
  rw [hf.slab_trace hlink hgap hc H.away hn₄ hd b]
  have hr := hm s hs
  rw [Real.rpow_natCast] at hr
  exact hr

end Polygon.Hexagon.Packet.Spectral.Charts

