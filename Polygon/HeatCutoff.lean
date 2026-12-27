import Polygon.HeatCutoffLimits
import Polygon.HeatCutLimits

/-! # Local four-time estimate with a convex competitor

Rescale the whole-cluster limits by the fraction of the joint cost paid
by the cut. Positivity supplies a one-sided bound at the earliest
observation. Its control of the tail gives equalities at all later nodes.
These equations contradict the finite-dimensional four-time test. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology Set OrbitFactor

variable {R : Body} {Q : Body → Body} {L : ℝ → ℝ} {e T : ℝ}

private theorem scale_prefix (K : Body) (hQ : K.pts ⊆ (Q K).pts)
    (t B : ℝ) (m : ℕ) :
    (loss Q K / B) * ((firstHeat (Q K) t m - firstHeat K t m) / loss Q K) =
      (firstHeat (Q K) t m - firstHeat K t m) / B := by
  by_cases hz : loss Q K = 0
  · have he := strict_unconditional hQ (sub_eq_zero.mp hz).symm
    have h : Q K = K := by
      cases h' : Q K
      rw [h'] at he
      cases K
      simp_all only
    rw [h,sub_self,zero_div,mul_zero,zero_div]
  · field_simp

theorem AtScale.compare (hc : AtScale R Q L e T) {K : ℕ → Body}
    (hk : Approaches K R) (hq : Approaches (Q ∘ K) R)
    (hQ : ∀ K : Body, K.pts ⊆ (Q K).pts)
    {B : ℕ → ℝ} {β : ℝ} (hB : ∀ i, 0 < B i)
    (hb : Tendsto (fun i => loss Q (K i) / B i) atTop (𝓝 β))
    {a : ℝ → ℝ} {S : Set ℝ} (he : 0 < e) (hT : 0 < T) (hs : e^2*T ∈ S)
    (ho : ∀ t ∈ S, 0 < t → Clusters.Observed (Q ∘ K) K B t (a t)) :
    ∃ g : ℝ → ℝ, (∀ t, 0 < t → |g t| ≤ L t) ∧
      (β = 0 ∨ Four.bracket e (fun x => g (x^2*T)) ≤ -Real.exp (-0.28/T)) ∧
      β * g (e^2*T) ≤ a (e^2*T) ∧ ∀ t ∈ S, e^2*T < t → a t = β * g t := by
  obtain ⟨φ,c,g,hφ,hc',hg,hL,hbr⟩ := hc K hk
  have hscale := hb.comp hφ.tendsto_atTop
  have hp : 0 < e^2*T := by positivity
  have hS (H : ℕ) (t : ℝ) (ht : 0 < t) :
      Tendsto (fun i => (firstHeat (Q (K (φ i))) t (gapCutoff R H) -
        firstHeat (K (φ i)) t (gapCutoff R H))/B (φ i)) atTop (𝓝 (β*c H t)) := by
    apply (hscale.mul (hc' H t ht)).congr'
    exact Eventually.of_forall fun i => scale_prefix _ (hQ _) _ _ _
  have hobs (t : ℝ) (ht : t ∈ S) (ht' : 0 < t) :
      Clusters.Observed ((Q ∘ K) ∘ φ) (K ∘ φ) (B ∘ φ) t (a t) :=
    (show Tendsto _ _ _ from ho t ht ht').comp hφ.tendsto_atTop
  have hf := variationalFacts Trials.exists_admissible strict_unconditional
  obtain ⟨h₁,h₂⟩ := Clusters.observed_times
    (Q:=(Q ∘ K) ∘ φ) (K:=K ∘ φ) (B:=B ∘ φ)
    (c:=fun H t => β*c H t) (g:=fun t => β*g t)
    (gapCutoff_cofinal R) (eigen_diverges R)
    (Selection.spectral_continuity scaled_inclusion (hq.subseq hφ))
    (fun _ => eigen_ordered _) (fun _ => hf.domain (hQ _))
    hp (fun _ => heat_summable _ hp) (fun i => hB (φ i)) hS
    (fun t ht => (hg t ht).const_mul β) (hobs _ hs hp)
  refine ⟨g,hL,hbr.imp_left ?_,h₁,fun t ht ht' =>
    tendsto_nhds_unique (hobs t ht (hp.trans ht')) (h₂ t ht')⟩
  intro hz
  refine tendsto_nhds_unique hscale ?_
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,hz,zero_div]

variable {n : ℕ} [NeZero n] {ι κ J : Type} [Fintype ι] [Fintype J]

set_option maxHeartbeats 1000000 in
theorem cut_local (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (t : κ → ℝ) (u : J → ℝ) {e T : ℝ} (he : 0 < e) (he' : e < 1/2)
    (hT : 0 < T) (ht : ∀ i, e^2*T < t i) (hs : ∀ i, t i ∈ range u)
    (hu : Four.AtNodes e (fun x => x^2*T ∈ range u))
    {L : ℝ → ℝ} (hc : AtScale R (Contact.Q hn hR) L e T)
    (ho : ∀ (v : ι → ℝ) (β : ℝ) (g : ℝ → ℝ), 0 ≤ β → β + ‖v‖ = 1 →
      (v ≠ 0 → LimitDirection (imageBall A) (‖v‖⁻¹ • v)) →
      (∀ s, 0 < s → |g s| ≤ L s) →
      (β = 0 ∨ Four.bracket e (fun x => g (x^2*T)) ≤ -Real.exp (-0.28/T)) →
      (∀ i, (Tail.marked_estimates hn hR).marked.fullRow A (t i) v = β * g (t i)) →
      Four.Contact e β (fun x => (Tail.marked_estimates hn hR).marked.fullRow A (x^2*T) v)
        (fun x => g (x^2*T)) → False) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ P K : Body, NGon n P → gap P R < r → gap K R < r →
      loss (Contact.Q hn hR) K + ‖coord hn R A.p (Contact.Q hn hR K) - coord hn R A.p P‖ ≤
        C * heatError u P K := by
  let Q := Contact.Q hn hR
  let p := coord hn R A.p
  let cost := fun P K => loss Q K + ‖p (Q K) - p P‖
  by_contra h
  obtain ⟨P,K,hP,hp,hk,hB,herr⟩ := sampled_failure R n u cost h
  let B := fun i => cost (P i) (K i)
  have hf := variationalFacts Trials.exists_admissible strict_unconditional
  have hb (i) : 0 ≤ loss Q (K i) :=
    sub_nonneg.mpr (hf.domain (Contact.Q_encloses hn hR (K i)) 0)
  obtain ⟨φ,v,β,hφ,hβ,hunit,hv,hlim⟩ := normalize
    (z:=fun i => p (Q (K i)) - p (P i)) hb hB (fun _ => rfl)
  have hP' (i) := hP (φ i)
  have hp' := hp.subseq hφ
  have hk' := hk.subseq hφ
  have hq := Contact.Q_close hn hR hk'
  obtain ⟨hx,hx'⟩ := mark_image hn hR A (P:=Q ∘ (K ∘ φ))
    (fun _ => Contact.Q_polygon hn hR _) hq
  obtain ⟨hy,hy'⟩ := mark_image hn hR A hP' hp'
  have hB' (i) : 0 < (B ∘ φ) i := hB (φ i)
  have hd := limit_unit hx hy (hx'.and hy') hB' hv
  let a := fun s => (Tail.marked_estimates hn hR).marked.fullRow A s v
  have hobs (s : ℝ) (h₁ : s ∈ range u) (h₂ : 0 < s) :
      Clusters.Observed (Q ∘ (K ∘ φ)) (K ∘ φ) (B ∘ φ) s (a s) := by
    refine sampled_observed hn hR A hP' hp' hk' hB' (fun i =>
      le_add_of_nonneg_left (hb (φ i))) hv h₂ ?_
    exact (show Tendsto _ _ _ from herr s h₁).comp hφ.tendsto_atTop
  obtain ⟨g,hL,hbr,hfirst,hlater⟩ := hc.compare hk' hq (Contact.Q_encloses hn hR)
    hB' hlim (a:=a) (S:=range u) he hT hu.1 hobs
  have hl (x : ℝ) (hm : x^2*T ∈ range u) (he'' : e < x) :
      a (x^2*T) = β * g (x^2*T) :=
    hlater _ hm (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ he'' he.le
      (by decide : 2 ≠ 0)) hT)
  exact ho v β g hβ hunit hd hL hbr (fun i => hlater _ (hs i) (ht i))
    ⟨hfirst,hl _ hu.2.1 he',hl _ hu.2.2.1 (by linarith),hl _ hu.2.2.2 (by linarith)⟩

end Polygon.HeatSample
