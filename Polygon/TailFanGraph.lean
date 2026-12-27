import Polygon.TailSmoothTransport
import Polygon.CapacityLipRealization
import Polygon.CapacityLipGradient

/-! A bi-Lipschitz change of variables between convex bodies pairs
the two real energy spaces on a linear subspace. Each projection
contains every smooth trial on its own body. -/
noncomputable section
namespace Polygon.Tail.Physical
open MeasureTheory Set Filter
open scoped NNReal

variable {K R : Body}

def LipGraph (K R : Body) (T : Plane ≃ Plane) (f : H K × H R) : Prop :=
  ∃ (u : Plane → ℝ) (a b : ℝ≥0), LipschitzWith a u ∧ LipschitzWith b (u ∘ T) ∧
    (∀ᵐ x ∂volume, embed K f.1 x = u x) ∧ (∀ᵐ x ∂volume, embed R f.2 x = u (T x))

private lemma lip_of_trial {f : H K} (h : trial f) :
    ∃ (u : Plane → ℝ) (a : ℝ≥0), LipschitzWith a u ∧
      (∀ x ∉ K.pts, u x = 0) ∧ (∀ᵐ x ∂volume, embed K f x = u x) := by
  obtain ⟨u,hu,hs,he⟩ := h
  obtain ⟨a,ha⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hu.cp hu.cd (by simp)
  refine ⟨u,a,ha,?_,?_⟩
  · intro x hx
    by_contra hn
    exact hx (interior_subset (hs (subset_tsupport u hn)))
  have hv : (Strict.pair hu).1 = embed K f := congrArg Prod.fst he
  rw [← hv]
  exact (Strict.scalar_mem hu).coeFn_toLp

private lemma lift_to_energy {u : Plane → ℝ} {a : ℝ≥0} (ha : LipschitzWith a u)
    (hs : ∀ x ∉ K.pts, u x = 0) :
    ∃ f : H K, ∀ᵐ x ∂volume, embed K f x = u x := by
  obtain ⟨w,hw⟩ := Capacity.Dirichlet.realize_lip ha hs
  exact ⟨⟨w,Capacity.Dirichlet.pair_mem w⟩,hw⟩

private lemma embed_add_ae {f g : H K} {u v : Plane → ℝ}
    (hf : ∀ᵐ x ∂volume, embed K f x = u x)
    (hg : ∀ᵐ x ∂volume, embed K g x = v x) :
    ∀ᵐ x ∂volume, embed K (f+g) x = u x + v x := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (embed K f) (embed K g),hf,hg] with x h h₁ h₂
  rw [h,Pi.add_apply,h₁,h₂]

private lemma embed_smul_ae (c : ℝ) {f : H K} {u : Plane → ℝ}
    (hf : ∀ᵐ x ∂volume, embed K f x = u x) :
    ∀ᵐ x ∂volume, embed K (c • f) x = c • u x := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (embed K f),hf] with x h h₁
  rw [h,Pi.smul_apply,h₁]

private lemma embed_zero_ae (K : Body) : ∀ᵐ x ∂volume, embed K 0 x = 0 := by
  have hz : embed K 0 = 0 := by
    simpa only [zero_smul] using (embed K).map_smul (0 : ℝ) (0 : H K)
  rw [hz]
  exact Lp.coeFn_zero ℝ 2 volume

private def lipRelation (K R : Body) (T : Plane ≃ Plane) : Submodule ℝ (H K × H R) where
  carrier := {f | LipGraph K R T f}
  zero_mem' := ⟨fun _ => 0,0,0,LipschitzWith.const _,LipschitzWith.const _,
    embed_zero_ae K,embed_zero_ae R⟩
  add_mem' := by
    rintro f g ⟨u,a,b,ha,hb,hf,hf'⟩ ⟨v,c,d,hc,hd,hg,hg'⟩
    exact ⟨fun x => u x + v x,a+c,b+d,ha.add hc,hb.add hd,
      embed_add_ae hf hg,embed_add_ae (u := u ∘ T) (v := v ∘ T) hf' hg'⟩
  smul_mem' := by
    rintro c f ⟨u,a,b,ha,hb,hf,hf'⟩
    exact ⟨fun x => c • u x,‖c‖₊*a,‖c‖₊*b,
      (lipschitzWith_smul c).comp ha,(lipschitzWith_smul c).comp hb,
      embed_smul_ae c hf,embed_smul_ae (u := u ∘ T) c hf'⟩

theorem graph (K R : Body) (T : Plane ≃ Plane) {L M₀ : ℝ≥0}
    (hT : LipschitzWith L T) (hS : LipschitzWith M₀ T.symm) (he : T '' R.pts = K.pts) :
    ∃ S : Submodule ℝ (H K × H R), Covers (K:=K) (R:=R) {x | x ∈ S} ∧
      ∀ f ∈ S, LipGraph K R T f := by
  have hm (x : Plane) : x ∈ K.pts ↔ T.symm x ∈ R.pts := by
    rw [← he,mem_image_equiv]
  refine ⟨lipRelation K R T,⟨?_,?_⟩,fun _ hf => hf⟩
  · intro f hf
    obtain ⟨u,a,ha,hs,hu⟩ := lip_of_trial hf
    have hz : ∀ x ∉ R.pts, (u ∘ T) x = 0 := by
      intro x hx
      apply hs
      rw [hm,T.symm_apply_apply]
      exact hx
    obtain ⟨g,hg⟩ := lift_to_energy (ha.comp hT) hz
    exact ⟨g,u,a,a*L,ha,ha.comp hT,hu,hg⟩
  intro g hg
  obtain ⟨v,b,hb,hs,hv⟩ := lip_of_trial hg
  have hz : ∀ x ∉ K.pts, (v ∘ T.symm) x = 0 :=
    fun x hx => hs (T.symm x) (fun h => hx ((hm x).mpr h))
  obtain ⟨f,hf⟩ := lift_to_energy (hb.comp hS) hz
  have hi : (v ∘ T.symm) ∘ T = v := by funext x; simp
  refine ⟨f,v ∘ T.symm,b*M₀,b,hb.comp hS,by rwa [hi],hf,?_⟩
  simpa using hv

end Polygon.Tail.Physical
