import Polygon.OrbitFactorPolynomial
import Polygon.Secants

/-! # Simultaneous translation in a fixed direction

Expanding a polynomial along a line gives a finite sum of products of
continuous scalar functions and polynomials. Averaging the latter over
the finite group expresses all translated differences in invariant
coordinates with coefficients continuous in the translation parameter. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology OrbitMetric OrbitFactor

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem poly_comp {p : V → ℝ} (hp : p ∈ polys V) (L : W →ₗ[ℝ] V) :
    (fun x => p (L x)) ∈ polys W := by
  induction hp using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨K,rfl⟩ := hx
    exact Algebra.subset_adjoin (Set.mem_range_self (K.comp L))
  | algebraMap r => exact (polys W).algebraMap_mem r
  | add _ _ _ _ h₁ h₂ => exact (polys W).add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact (polys W).mul_mem h₁ h₂

private theorem expansion {p : V → ℝ} (hp : p ∈ polys V) (e : V) :
    ∃ (I : Type) (_ : Fintype I) (r : I → ℝ → ℝ) (q : I → V → ℝ),
      (∀ i, Continuous (r i)) ∧ (∀ i, q i ∈ polys V) ∧
      ∀ x : V, ∀ t : ℝ, p (x+t • e) = ∑ i, r i t * q i x := by
  induction hp using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨L,rfl⟩ := hx
    refine ⟨Bool,inferInstance,(fun i => if i then id else fun _ => 1),
      (fun i => if i then fun _ => L e else ⇑L),?_,?_,?_⟩
    · intro i
      cases i <;> simp <;> fun_prop
    · intro i
      cases i
      · exact Algebra.subset_adjoin (Set.mem_range_self L)
      · exact (polys V).algebraMap_mem (L e)
    · intro x t
      simp [add_comm]
  | algebraMap c =>
    exact ⟨Unit,inferInstance,(fun _ _ => 1),(fun _ _ => c),fun _ => continuous_const,
      (fun _ => (polys V).algebraMap_mem c),fun x t => by simp⟩
  | add p q _ _ h₁ h₂ =>
    obtain ⟨I,hI,r,u,hr,hu,he⟩ := h₁
    obtain ⟨J,hJ,s,v,hs,hv,hf⟩ := h₂
    refine ⟨I ⊕ J,inferInstance,Sum.elim r s,Sum.elim u v,?_,?_,?_⟩
    · rintro (i|j)
      · exact hr i
      · exact hs j
    · rintro (i|j)
      · exact hu i
      · exact hv j
    · intro x t
      simp only [Pi.add_apply,he,hf,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  | mul p q _ _ h₁ h₂ =>
    obtain ⟨I,hI,r,u,hr,hu,he⟩ := h₁
    obtain ⟨J,hJ,s,v,hs,hv,hf⟩ := h₂
    refine ⟨I × J,inferInstance,(fun k => r k.1 * s k.2),(fun k => u k.1 * v k.2),
      (fun k => (hr k.1).mul (hs k.2)),(fun k => (polys V).mul_mem (hu _) (hv _)),?_⟩
    intro x t
    simp only [Pi.mul_apply,he,hf,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring


section
variable {G E ι : Type} [Group G] [Fintype G] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : G →* (E →ₗ[ℝ] E)} {p : ι → E → ℝ} {e : E}

private lemma averaged {q : E → ℝ} (hq : q ∈ polys E) (hp : Generates ρ p) :
    ∃ F : (ι → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧
      ∀ x, F (coords p x) = transfer ρ q x := by
  refine poly_factor (hp.2 _ ?_ (transfer_inv ρ q))
  have hh : (∑ g : G, (fun x => q (ρ g x))) ∈ polys E :=
    (polys E).sum_mem fun g _ => poly_comp hq _
  simpa only [show transfer ρ q = ∑ g : G, (fun x => q (ρ g x)) by
    funext x; rw [transfer_apply,Finset.sum_apply]] using hh

private lemma translated_expansion (hp : Generates ρ p) (he : ∀ g, ρ g e = e)
    {u : E → ℝ} (hu : u ∈ polys E) (hi : ∀ g x, u (ρ g x) = u x) :
    ∃ (I : Type) (_ : Fintype I) (r : I → ℝ → ℝ) (q : I → (ι → ℝ) → ℝ),
      (∀ i, Continuous (r i)) ∧ (∀ i, AnalyticAt ℝ (q i) 0) ∧
      ∀ x : E, ∀ t : ℝ, u (x+t • e) = ∑ i, r i t * q i (coords p x) := by
  obtain ⟨I,hI,r,f,hr,hf,h⟩ := expansion hu e
  choose q hq hq' using fun i => averaged (hf i) hp
  let N : ℝ := Fintype.card G
  have hN : N ≠ 0 := by unfold N; positivity
  refine ⟨I,hI,fun i t => N⁻¹ * r i t,q,fun i => continuous_const.mul (hr i),hq,?_⟩
  intro x t
  have heq (g : G) : u (ρ g x + t • e) = u (x+t • e) := by
    simpa only [map_add,map_smul,he] using hi g (x+t • e)
  symm
  simp only [hq',transfer_apply,mul_assoc,← Finset.mul_sum]
  have hd (i) : r i t * (∑ g, f i (ρ g x)) = ∑ g, r i t * f i (ρ g x) :=
    Finset.mul_sum _ _ _
  simp only [hd]
  rw [Finset.sum_comm]
  have hh (g : G) : (∑ i, r i t * f i (ρ g x)) = u (x+t • e) :=
    (h (ρ g x) t).symm.trans (heq g)
  simp only [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hN _

/-- A common small displacement parallel to the fixed line leaves each
normalized secant unchanged in the limit. The preimages need not be small. -/
theorem translate_limit (hp : Generates ρ p) (hi : ∀ i g x, p i (ρ g x) = p i x)
    (he : ∀ g, ρ g e = e) {x y : ℕ → E} {t B : ℕ → ℝ} {v : ι → ℝ}
    (ht : Tendsto t atTop (𝓝 0))
    (hx : Tendsto (coords p ∘ x) atTop (𝓝 0)) (hy : Tendsto (coords p ∘ y) atTop (𝓝 0))
    (hB : ∀ k, 0 < B k) (hb : ∀ k, ‖coords p (x k) - coords p (y k)‖ ≤ B k)
    (hv : Tendsto (fun k => (B k)⁻¹ • (coords p (x k) - coords p (y k))) atTop (𝓝 v)) :
    Tendsto (fun k => (B k)⁻¹ •
      (coords p (x k + t k • e) - coords p (y k + t k • e))) atTop (𝓝 v) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  obtain ⟨I,hI,r,q,hr,hq,h⟩ := translated_expansion hp he (hp.1 i) (hi i)
  let L := ∑ j, r j 0 * fderiv ℝ (q j) 0 v
  have hL (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 0)) :
      Tendsto (fun k => ((B k)⁻¹ •
        (coords p (x k + w k • e) - coords p (y k + w k • e))) i) atTop (𝓝 L) := by
    have hs (j) := secant (hq j).hasStrictFDerivAt hx hy hB hb hv
    have hm := tendsto_finsetSum Finset.univ
      (fun j _ => (((hr j).tendsto 0).comp hw).mul (hs j))
    refine hm.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,coords,
      sub_sub_sub_cancel_right,h,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h0 := hL (fun _ => 0) tendsto_const_nhds
  simp only [zero_smul,add_zero] at h0
  have hl : v i = L := tendsto_nhds_unique (tendsto_pi_nhds.mp hv i) h0
  rw [hl]
  exact hL t ht

end
end Polygon.HeatSample
