import Polygon.OrbitWordParamConeTrace

/-! # High-order comparison with sectors specified solely by the marked geometry -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Charts

variable {N k r : ℕ} [NeZero N] [NeZero r] {R : Body} {C : Cutoff}
    {B : CircuitFamily N r k} {hn : 3 ≤ N} {hR : Regular N R} {hc : Away C}

/-- All choices concern the partition, time mesh and frequency band. -/
structure Setup (hn : 3 ≤ N) (hR : Regular N R) (hc : Away C) (B : CircuitFamily N r k) where
  mesh : Layout N
  radius : ℝ
  positive : 0 < radius
  valid : ∀ᶠ z in 𝓝 (0 : space N), mesh.Valid (body hn hR z) (displaced z) radius
  steps : ℕ
  time : ℝ
  short : |time| < radius
  elapsed : (steps:ℝ) * time = B.L
  band : Cutoff
  surrounds : Surrounds band (adjusted B hc)

theorem setup (hN : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R) (hc : Away C)
    (B : CircuitFamily N r k) : Nonempty (Setup hn hR hc B) := by
  obtain ⟨D,H⟩ := surrounds (adjusted_away B hc)
  obtain ⟨ρ,hρ,A,hP⟩ := fixed hN hn hR
  obtain ⟨n,hn'⟩ := exists_nat_gt (|B.L|/ρ)
  have h₀ : 0 < (n:ℝ) := (div_nonneg (abs_nonneg _) hρ.le).trans_lt hn'
  refine ⟨A,ρ,hρ,hP,n,B.L/n,?_,mul_div_cancel₀ _ h₀.ne',D,H⟩
  rw [abs_div,abs_of_pos h₀,div_lt_iff₀ h₀,mul_comm]
  exact (div_lt_iff₀ hρ).mp hn'

namespace Setup

variable (S : Setup hn hR hc B)

open Classical in
/-- The comparison domains have no frequency parameter. -/
def domains (z : space N) (i : Fin S.mesh.count) : Body :=
  if hv : S.mesh.Valid (body hn hR z) (displaced z) S.radius then
    (hv.2.2 i).choose else body hn hR z

theorem shape : ∀ᶠ z in 𝓝 (0 : space N), ∀ i,
    (S.domains z i).pts =
      corner (displaced z) (S.mesh.edge i) (S.mesh.c i) (3*S.radius) := by
  filter_upwards [S.valid] with z hz i
  rw [domains,dif_pos hz]
  exact (hz.2.2 i).choose_spec.1

def step (z : space N) (h : ℝ) : Operators (Mass (body hn hR z)) :=
  restrictTo (body hn hR z) (S.mesh.half (S.domains z) S.band h S.time)

def trace (x : space N) (h s : ℝ) :=
  bandTrace (domain hn hR x h s) (adjusted B hc) h (S.step (h • s • x) h ^ S.steps)

/-- The power estimate is uniform over an entire fixed neighborhood.
The order can be chosen after the sector domains and time mesh are fixed. -/
theorem powers (p : ℕ) (hp : 0 < p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ hz in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0 : space N),
      let h := hz.1
      let z := hz.2
      ‖nested (body hn hR z) S.band h S.time ^ S.steps -
        S.step z h ^ S.steps‖ ≤ M * h^p := by
  obtain ⟨M,hM,hb⟩ := S.mesh.rapid S.surrounds.away S.positive p
  have hz : Tendsto (fun h : ℝ => M*h^p) (𝓝[>] 0) (𝓝 0) := by
    have hm : Continuous (fun h : ℝ => M * h ^ p) := by fun_prop
    simpa only [zero_pow hp.ne',mul_zero] using
      (hm.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  refine ⟨M*3^S.steps,by positivity,?_⟩
  have hu := hz.eventually (eventually_lt_nhds zero_lt_one)
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  filter_upwards [tendsto_fst.eventually hh,tendsto_fst.eventually hu,
    tendsto_snd.eventually S.valid,tendsto_snd.eventually S.shape] with a hh hu hv hs
  rcases a with ⟨h,z⟩
  dsimp only at hh hu hv hs ⊢
  obtain ⟨Q,hQ,he⟩ := hb _ _ hv
  have hq : Q = S.domains z := by
    funext i
    have hh := (hQ i).trans (hs i).symm
    exact (show ∀ A B : Body, A.pts = B.pts → A = B by
      rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ h
      change a = b at h
      subst b
      rfl) _ _ hh
  subst Q
  change 0 < h at hh
  rw [mul_right_comm M]
  exact power_estimate (by positivity) hu.le (S.surrounds.nested_bound _ _ _)
    ((restrictTo_difference _ _ _).trans (he h S.time hh S.short)) S.steps


/-- The two powers lost by taking the final trace do not limit the order. -/
theorem compare (x : space N) (q : ℝ) :
    OperatorError hn hR (adjusted B hc) x q
      (fun h s => B.unscaled C hn hR h (s • x) - S.trace x h s) := by
  obtain ⟨p,hp⟩ := exists_nat_gt (max 0 (q+2))
  have h₀ : 0 < (p:ℝ) := (le_max_left _ _).trans_lt hp
  obtain ⟨M,hM,he⟩ := S.powers p (by exact_mod_cast h₀)
  obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp he
  refine ⟨M,?_⟩
  filter_upwards [ha,Cone.along_arc x hb,self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
      with h h₁ h₂ hh hu s hs
  change 0 < h at hh
  let K := domain hn hR x h s
  let F := nested K S.band h S.time ^ S.steps
  let G : Operators (Mass K) := S.step (h • s • x) h ^ S.steps
  have hfg : ‖F - G‖ ≤ M * h^p := hab h₁ (h₂ s hs)
  refine ⟨F-G,hfg.trans (mul_le_mul_of_nonneg_left ?_ hM),?_⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh hu.le ((le_max_right _ _).trans hp.le)
  have h₃ := S.surrounds.resolve K h (List.replicate S.steps (singleStep S.time))
  rw [repeat_roll,repeat_time,S.elapsed] at h₃
  rw [bandTrace_sub K (adjusted B hc) hh,physical hn hR hc B]
  have h₄ : bandTrace K (adjusted B hc) h F =
      bandTrace K (adjusted B hc) h (Hexagon.Packet.Spectral.U K B.L) := by
    unfold F bandTrace
    rw [h₃]
  rw [h₄]
  rfl

end Setup
end Polygon.Transfer.NormalForm.Sectors
