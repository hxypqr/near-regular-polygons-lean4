import Polygon.Variational
import Polygon.Local

/-! # Inverse bound on the polygon stratum

When both competitors have the prescribed number of sides, one can work
with their own coordinates. No supporting polygon or boundary variation
estimate is used in this argument. -/
noncomputable section
namespace Polygon.Chart
open Filter Topology
variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Chart n R E)

theorem vanishing_secant
    {P K : ℕ → Body} (hP : ∀ i, NGon n (P i)) (hK : ∀ i, NGon n (K i))
    (hp : Approaches P R) (hk : Approaches K R)
    {B : ℕ → ℝ} (hB : ∀ i, 0 < B i)
    (hbound : ∀ i, ‖D.p (P i) - D.p (K i)‖ ≤ B i)
    {v : E} (hv : Tendsto (fun i => (B i)⁻¹ • (D.p (P i) - D.p (K i))) atTop (𝓝 v))
    (herr : ∀ j, Tendsto (fun i => (eigen (P i) j - eigen (K i) j) / B i) atTop (𝓝 0)) :
    v = 0 := by
  apply D.separates
  intro t ht
  refine tendsto_nhds_unique (D.jetLimit t ht v) (tendsto_const_nhds.congr' ?_)
  filter_upwards with H
  have lim := secant (D.smooth H t ht) (D.center hP hp) (D.center hK hk) hB hbound hv
  have small := Clusters.prefix_small (P := P) (K := K) hB
    (fun i => eigen_nonneg (P i)) (fun i => eigen_nonneg (K i)) herr (D.m H) ht
  obtain ⟨r, hr, he⟩ := D.factor H t ht
  unfold Approaches at hp hk
  refine tendsto_nhds_unique (small.congr' ?_) lim
  filter_upwards [hp.eventually (gt_mem_nhds hr), hk.eventually (gt_mem_nhds hr)] with i hi hj
  rw [he _ (hP i) hi, he _ (hK i) hj]

theorem polygon_local [FiniteDimensional ℝ E] :
    ∃ (r C : ℝ) (J : ℕ), 0 < r ∧ 0 < C ∧ 0 < J ∧
      ∀ P K, NGon n P → NGon n K → gap P R < r → gap K R < r →
      ∀ δ, 0 ≤ δ → Matches P K J δ → ‖D.p P - D.p K‖ ≤ C * δ := by
  classical
  let B (P K : Body) := if NGon n K then ‖D.p P - D.p K‖ else 0
  by_contra h
  have bad : ¬ ∃ (r C : ℝ) (J : ℕ), 0 < r ∧ 0 < C ∧ 0 < J ∧
      ∀ P K, NGon n P → gap P R < r → gap K R < r →
      ∀ δ, 0 ≤ δ → Matches P K J δ → B P K ≤ C * δ := by
    rintro ⟨r,C,J,hr,hC,hJ,l⟩
    apply h
    refine ⟨r,C,J,hr,hC,hJ,?_⟩
    intro P K hP hK hp hk δ hδ hm
    simpa only [B, if_pos hK] using l P K hP hp hk δ hδ hm
  obtain ⟨P,K,hP,hp,hk,hB,herr⟩ := bad_sequence bad
  have hK (i) : NGon n (K i) := by
    by_contra hn
    simpa [B,hn] using hB i
  have eq (i) : B (P i) (K i) = 0 + ‖D.p (P i) - D.p (K i)‖ := by
    simp [B,hK i]
  obtain ⟨φ,v,β,hφ,_,hunit,hv,hb⟩ :=
    normalize (z := fun i => D.p (P i) - D.p (K i)) (b := fun _ => 0)
      (fun _ => le_rfl) hB eq
  have hzero := D.vanishing_secant (P := P ∘ φ) (K := K ∘ φ)
    (fun i => hP (φ i)) (fun i => hK (φ i)) (hp.subseq hφ) (hk.subseq hφ)
    (B := fun i => B (P (φ i)) (K (φ i))) (fun i => hB (φ i))
    (fun i => by simp [Function.comp_apply, B,hK]) hv
    (fun j => (herr j).comp hφ.tendsto_atTop)
  have hβ : β = 0 := tendsto_nhds_unique hb (by simpa only [zero_div] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ))))
  simp [hzero, hβ] at hunit

end Polygon.Chart
