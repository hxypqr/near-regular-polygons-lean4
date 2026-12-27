import Polygon.HeatShiftExpansion
import Polygon.HeatSampleLower
import Polygon.OrbitFactorHeat
import Polygon.OrbitMarkFixed
import Polygon.OrbitMarkDimension

/-! # Removing the common dilation parameter from invariant secants

Take an invariant functional equal to one on the dilation and translate
both marks so that the second lies in its kernel. The functional factors
through the invariant coordinates. Hence the translation tends to zero
even when the two marks are given only through their invariant images.
The normalized difference is asymptotically unchanged. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology Set OrbitMetric OrbitFactor OrbitMark

variable {G E ι : Type} [Group G] [Fintype G] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma functional (ρ : G →* (E →ₗ[ℝ] E)) {e : E}
    (he : e ≠ 0) (hfix : ∀ g, ρ g e = e) :
    ∃ L : E →ₗ[ℝ] ℝ, L e = 1 ∧ ∀ g x, L (ρ g x) = L x := by
  obtain ⟨u,hu,_⟩ := Submodule.exists_le_ker_of_notMem
    (show e ∉ (⊥ : Submodule ℝ E) from by simpa using he)
  let T : E →ₗ[ℝ] ℝ := ∑ g, u.comp (ρ g)
  have ht (x) : T x = transfer ρ u x := by
    simp only [T,LinearMap.sum_apply,LinearMap.comp_apply,transfer_apply]
  have hT : T e ≠ 0 := by
    rw [ht,transfer_apply]
    simp only [hfix,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_ne_zero (by positivity) hu
  refine ⟨(T e)⁻¹ • T,inv_mul_cancel₀ hT,fun g x => ?_⟩
  simp only [LinearMap.smul_apply,ht,transfer_inv]

private lemma parameter_poly (p : ι → E → ℝ) (hp : ∀ i, p i ∈ polys E)
    (L : E →ₗ[ℝ] ℝ) (a : (ι → ℝ) →L[ℝ] ℝ) :
    (fun w : E × ↥(LinearMap.ker L) => a (coords p w.1 - coords p w.2)) ∈
      polys (E × ↥(LinearMap.ker L)) := by
  classical
  let V := E × ↥(LinearMap.ker L)
  let X : V →ₗ[ℝ] E := LinearMap.fst _ _ _
  let Y : V →ₗ[ℝ] E := (LinearMap.ker L).subtype.comp (LinearMap.snd _ _ _)
  have he (z : ι → ℝ) : a z = ∑ i, z i * a (Pi.single i 1) := by
    have h (i) : Pi.single i (z i) = z i • (Pi.single i 1 : ι → ℝ) := by
      ext j
      by_cases hij : i = j
      · simp [hij]
      · simp [Pi.single_eq_of_ne (Ne.symm hij)]
    have hh := congrArg a (Finset.univ_sum_single z)
    simpa only [map_sum,h,map_smul,smul_eq_mul] using hh.symm
  have H : (∑ i, (fun w : V => (p i (X w) - p i (Y w)) * a (Pi.single i 1))) ∈
      polys V := by
    refine (polys V).sum_mem fun i _ => ?_
    exact (polys V).mul_mem ((polys V).sub_mem (poly_comp (hp i) X) (poly_comp (hp i) Y))
      ((polys V).algebraMap_mem (a (Pi.single i 1)))
  convert H using 1
  funext w
  rw [he,Finset.sum_apply]
  simp only [Pi.sub_apply,coords,sub_sub_sub_cancel_right]
  rfl

private lemma parameter_limit {ρ : G →* (E →ₗ[ℝ] E)} {p : ι → E → ℝ}
    (hp : Generates ρ p) (hi : ∀ i g x, p i (ρ g x) = p i x)
    {e : E} (he : ∀ g, ρ g e = e)
    (L : E →ₗ[ℝ] ℝ) (hL : L e = 1) (hfix : ∀ g x, L (ρ g x) = L x)
    (v : ι → ℝ) (hv : LimitDirection (range (coords p)) v) :
    ∃ (x : ℕ → E × ↥(LinearMap.ker L)) (s : ℕ → ℝ), Tendsto s atTop atTop ∧
      Tendsto (fun k => s k • (coords p (x k).1 - coords p (x k).2)) atTop (𝓝 v) := by
  obtain ⟨a,b,ha,hb,hab,ha',hb',hv'⟩ := hv
  choose x hx using ha
  choose y hy using hb
  have hx' : coords p ∘ x = a := funext hx
  have hy' : coords p ∘ y = b := funext hy
  let B := fun k => ‖a k - b k‖
  have hB (k) : 0 < B k := norm_sub_pos_iff.mpr (hab k)
  have htB : Tendsto B atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hB⟩
    simpa only [sub_zero,norm_zero] using (ha'.sub hb').norm
  let t := fun k => -L (y k)
  have ht : Tendsto t atTop (𝓝 0) := by
    obtain ⟨F,hF,h⟩ := poly_factor (hp.2 (⇑L) (Algebra.subset_adjoin (mem_range_self L)) hfix)
    have h₀ := h 0
    rw [coords_zero,map_zero] at h₀
    have hh := (hF.continuousAt.tendsto.comp hb').neg
    rw [h₀,neg_zero] at hh
    exact hh.congr' (Eventually.of_forall fun k => by
      simp only [Function.comp_apply,t,← hy k,h])
  let z := fun k => y k + t k • e
  have hz (k) : z k ∈ LinearMap.ker L := by
    simp [LinearMap.mem_ker,z,t,map_add,map_smul,hL]
  refine ⟨fun k => (x k + t k • e,⟨z k,hz k⟩),fun k => (B k)⁻¹,
    tendsto_inv_nhdsGT_zero.comp htB,?_⟩
  exact translate_limit hp hi he ht (x:=x) (y:=y)
    (by rwa [hx']) (by rwa [hy']) hB (fun k => by rw [hx,hy])
    (by simpa only [hx,hy] using hv')

variable {n : ℕ} [NeZero n]

theorem shifted_all (hn : 3 ≤ n) (A : Invariants n ι) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (f : V → (ι → ℝ)),
      Module.finrank ℝ V = 4*n-7 ∧
      (∀ l : (ι → ℝ) →L[ℝ] ℝ, (fun v => l (f v)) ∈ polys V) ∧
      ∀ v, LimitDirection (range (coords A.p)) v → ∃ (x : ℕ → V) (s : ℕ → ℝ),
        Tendsto s atTop atTop ∧ Tendsto (fun i => s i • f (x i)) atTop (𝓝 v) := by
  obtain ⟨L,hL,hfix⟩ := functional (action n) (dilation_ne hn) (dilation_fixed hn)
  let V := ↥(space n) × ↥(LinearMap.ker L)
  refine ⟨V,inferInstance,inferInstance,inferInstance,
    (fun w => coords A.p w.1 - coords A.p w.2),?_,parameter_poly A.p A.generates.1 L,
    parameter_limit A.generates A.invariant (dilation_fixed hn) L hL hfix⟩
  have hsurj : Function.Surjective L := fun y => ⟨y • dilation hn, by simp [hL]⟩
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self,dimension hn] at hr
  unfold V
  rw [Module.finrank_prod,dimension hn]
  omega

theorem shifted (hn : 3 ≤ n) (A : Invariants n ι) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (f : V → (ι → ℝ)),
      Module.finrank ℝ V = 4*n-7 ∧
      (∀ l : (ι → ℝ) →L[ℝ] ℝ, (fun v => l (f v)) ∈ polys V) ∧
      ∀ v, LimitDirection (coords A.p '' Metric.closedBall 0 (1/2)) v →
        ∃ (x : ℕ → V) (s : ℕ → ℝ),
          Tendsto s atTop atTop ∧ Tendsto (fun i => s i • f (x i)) atTop (𝓝 v) := by
  obtain ⟨V,hV,hN,hD,f,hf,hl,h⟩ := shifted_all hn A
  refine ⟨V,hV,hN,hD,f,hf,hl,fun v hv => h v ?_⟩
  obtain ⟨x,y,hx,hy,he,hx',hy',ht⟩ := hv
  exact ⟨x,y,fun k => image_subset_range _ _ (hx k),fun k => image_subset_range _ _ (hy k),
    he,hx',hy',ht⟩

end Polygon.HeatSample
