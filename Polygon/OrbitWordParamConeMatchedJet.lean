import Polygon.OrbitWordParamConeWindowData

/-! # A pointwise stationary estimate for all the site cuts of a moving plan -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor
open scoped SchwartzMap
variable {n m : ℕ} [NeZero n] {D : Circuit n (m+1)} {R : Body}
variable {C : Cutoff} {x : space n} {s : Arms m} {Y : Plan D C x} {L : ℝ}

def Plan.Smooth (Y : Plan D C x) {s : Arms m} {h t p : ℝ}
    (F : Anchored D (h • t • x) s p) (a : V m → ℂ) (A B : ℝ) :=
  Jet A B (transport F.g F.U (fun u => a u * movingSymbol D Y.P.gates
    (sampled D (h • t • x) (shiftCut D (h • t • x) s))
    (lengths D (h • t • x)) (shiftCut D (h • t • x) s) h p u))

theorem Plan.jet_bound (Y : Plan D C x) (hn : 3 ≤ n) (hc : Away C)
    (hL : totalLength D.legs 0 = L) (A B : ℝ) :
    ∃ M : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ p : ℝ, C.band.weight p ≠ 0 →
      ∀ s, Y.supports s → ∀ F : Anchored D (h • t • x) s p, ∀ a : V m → ℂ,
      a 0 = 1 → Y.Smooth (h:=h) (t:=t) (s:=s) (p:=p) F a A B →
      ‖C.chi (m+1) p • siteIntegral D (h • t • x) Y.P.gates F a h -
        leadingDensity D C h (flightShift D L h (t • x)) p‖ ≤
        |C.chi (m+1) p| * (M * h^(((m:ℝ)+1)/2-1/2)) := by
  obtain ⟨b,hb⟩ := radial_error hn D hc x Y.P.M
  refine ⟨(2*π)^(((m:ℝ)+1)/2-1) * (jetConstant m A B + b),?_⟩
  filter_upwards [Y.radial,Y.drift,Y.P.estimate,hb,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h hr hd he ho hh hu t ht p hp s hs F a ha hj
  let z := C.chi (m+1) p • siteIntegral D (h • t • x) Y.P.gates F a h
  have hi := hr t ht s hs
  have hh' := hi.inside Y.P.positive
  have hm : Nonempty (MovingPatch Y.P L h p (t • x) A B z) := by
    refine ⟨duration D s,(sum_duration D _).trans hL,shiftCut D (h • t • x) s,hi,
      F,sampled D (h • t • x) _,?_,a,ha,hj,?_⟩
    · rw [sampled_zero _ _ hh']
      exact hd t ht
    exact congrArg (C.chi (m+1) p • ·)
      (siteIntegral_eq _ _ _ F a _ (fun j => (hh' j).1.trans (hh' j).2))
  obtain ⟨P⟩ := hm
  let W := (P.jet he hp).toPatch
  have hw := ho t ht p hp W.T W.s W.inside W.chart W.a W.origin
  let K := {A' : 𝓢(E m, ℂ) | major (fourierNormal A') ≤ jetConstant m A B}
  let Q : Window D C L h p (t • x) K b z :=
    ⟨W.T,W.elapsed,W.s,W.chart,W.a,W.A,W.change,W.uniform,hw,W.integral⟩
  exact Q.bound hh hu.le jetConstant_nonneg (fun _ ha => ha)


end Polygon.Transfer.NormalForm.Cone
