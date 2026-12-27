import Polygon.OrbitWordParamConeBounded

/-! # Physical slabs for prescribed regular delay gates -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab

lemma use_fixed {u : Angle} {g : Gate} (G : RegularGate u a b g) (hu : Legal u)
    (ha : 0 < a) (hr : r ∈ Ioo a b) (hs : s ∈ Ioo a b) :
    ∃ L : ℝ, L < r+s ∧ ∀ W : Slab, W.Supported → L < W.lo →
      W.hi < r+s+g.d → (∀ᶠ t in 𝓝 (r+s), W.Captures t) →
      ∃ U ∈ 𝓝 ((u,(r,s)) : Rays), W.Fits g U := by
  obtain ⟨har,hbr⟩ := hr
  obtain ⟨has,hbs⟩ := hs
  obtain ⟨S,L,_,hL,h⟩ := stable_gap (w:=u.1) (ψ:=u.2) hu (ha.trans har) (ha.trans has)
  refine ⟨L,hL,fun W hw hl hd hc => ?_⟩
  let U := {z : Rays | W.Clear S L z ∧ z.1 ∈ Metric.closedBall u g.d ∧ Legal z.1 ∧
    z.2.1 ∈ Icc a b ∧ z.2.2 ∈ Icc a b ∧ W.hi < z.2.1+z.2.2+g.d ∧ W.Captures (z.2.1+z.2.2)}
  let x : Rays := (u,(r,s))
  have hf : Continuous (fun z : Rays => z.2.1) := by fun_prop
  have hg : Continuous (fun z : Rays => z.2.2) := by fun_prop
  have hk : Continuous (fun z : Rays => z.2.1+z.2.2+g.d) := by fun_prop
  have hi : Tendsto Prod.fst (𝓝 x) (𝓝 u) := continuous_fst.tendsto x
  refine ⟨U,?_,?_,?_⟩
  · change ∀ᶠ z in 𝓝 x, z ∈ U
    filter_upwards [h,hi (Metric.closedBall_mem_nhds u g.pos),hi.eventually hu.near,
      (hf.tendsto x) (Icc_mem_nhds har hbr),(hg.tendsto x) (Icc_mem_nhds has hbs),
      (hk.tendsto x).eventually (eventually_gt_nhds hd),((hf.add hg).tendsto x).eventually hc]
      with z hz h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨⟨hl,hz.1,hz.2⟩,h₁,h₂,h₃,h₄,h₅,h₆⟩
  · intro j
    obtain ⟨C,hC,hc₁⟩ := compare S hl j
    obtain ⟨B,hB,hc₂⟩ := G.move_difference hw j
    refine ⟨C+a⁻¹*B,by positivity,fun z hz u p T => ?_⟩
    rcases hz with ⟨hz,hg,_,hr,hs,hD,H⟩
    have h₁ := hc₁ z hz (ha.trans_le hr.1) (ha.trans_le hs.1) H u p T
    have h₂ := hc₂ z.1 hg _ hr _ hs H hD u p
    refine (mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub _ (profile H.gate z u p T) _)
      (by positivity : 0 ≤ |p/u|^j)).trans ?_
    rw [mul_add]
    refine add_le_add h₁ ?_
    rw [profile,profile,←mul_sub,←smul_sub,norm_mul,norm_phase,one_mul,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (√(z.2.1*z.2.2))⁻¹),mul_left_comm]
    have he : a ≤ √(z.2.1*z.2.2) := by
      have hm := mul_le_mul hr.1 hs.1 ha.le (ha.le.trans hr.1)
      exact (Real.le_sqrt ha.le (by linarith [mul_pos ha ha])).2 (by rwa [sq])
    exact mul_le_mul (inv_anti₀ ha he) h₂ (by positivity) (by positivity)
  · intro ε he
    obtain ⟨B,hB,hb⟩ := G.uniform he
    refine ⟨B,hB,fun z hz => ?_⟩
    rcases hz with ⟨_,hg,hl,hr,hs,_⟩
    exact hb _ hg hl _ hr _ hs

lemma use_pair {u : Bool → Angle} {g : Bool → Gate}
    (G : ∀ e, Nonempty (RegularGate (u e) a b (g e))) (hu : ∀ e, Legal (u e))
    (ha : 0 < a) (hr : r ∈ Ioo a b) (hs : s ∈ Ioo a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Local, D.g = g ∧ r+s-ε < D.W.lo ∧ D.W.hi < r+s+ε ∧
      ∀ e, D.U e ∈ 𝓝 ((u e,(r,s)) : Rays) := by
  choose L hL h using fun e => use_fixed (G e).some (hu e) ha hr hs
  let d := min ε (min (g false).d (g true).d)
  have hd : 0 < d := lt_min hε (lt_min (g false).pos (g true).pos)
  have he : d ≤ ε := min_le_left ..
  have hg (e : Bool) : d ≤ (g e).d := by
    cases e
    · exact (min_le_right ..).trans (min_le_left ..)
    · exact (min_le_right ..).trans (min_le_right ..)
  obtain ⟨W,hW,hl,hd₁,hd₂,hw⟩ := localize (add_pos (ha.trans hr.1) (ha.trans hs.1))
    (max_lt (hL false) (hL true)) hd
  have hh (e : Bool) : L e < W.lo := by cases e; exact (max_lt_iff.mp hl).1;exact (max_lt_iff.mp hl).2
  choose U hU hF using fun e => h e W hW (hh e) (hd₂.trans_le (add_le_add_right (hg e) _)) hw
  choose V hv hb using fun e => (hF e).shrink (hu e) (ha.trans hr.1) (ha.trans hs.1) (hU e)
  exact ⟨⟨W,g,V,hW,hb⟩,rfl,by linarith,by linarith,hv⟩

end Slab


end Polygon.Transfer.NormalForm.Cone
