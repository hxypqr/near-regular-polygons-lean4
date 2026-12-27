import Polygon.OrbitSquareMapWeak

/-! # Closedness of the weak chain rule in both energy variables -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Filter Topology Set MeasureTheory Tail.Physical
open scoped RealInnerProductSpace
variable {R K : Body}

private lemma subseq {f : ℕ → H K} {u : H K} (hf : Tendsto f atTop (𝓝 u)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ᵐ p ∂volume,
      Tendsto (fun i => embed K (f (a i)) p) atTop (𝓝 (embed K u p)) ∧
      Tendsto (fun i => (f (a i)).val.val p) atTop (𝓝 (u.val.val p)) := by
  have hf₀ := ((embed K).continuous.tendsto u).comp hf
  have hf₁ : Tendsto (fun i => (f i).val.val) atTop (𝓝 u.val.val) :=
    ((show Continuous (fun w : H K => w.val.val) from
      continuous_subtype_val.comp continuous_subtype_val).tendsto u).comp hf
  obtain ⟨a,ha,hA⟩ := (tendstoInMeasure_of_tendsto_Lp hf₀).exists_seq_tendsto_ae
  obtain ⟨b,hb,hB⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hf₁.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨a ∘ b, ha.comp hb,?_⟩
  filter_upwards [hA,hB] with p h₁ h₂
  exact ⟨h₁.comp hb.tendsto_atTop,h₂⟩

set_option maxHeartbeats 800000 in
lemma chain_limit {x : Slice} {f : ℕ → H K} {g : ℕ → H R} {u : H K} {v : H R}
    (hf : Tendsto f atTop (𝓝 u)) (hg : Tendsto g atTop (𝓝 v))
    (ht : ∀ P : Plane → Prop, (∀ᵐ p ∂volume, P p) →
      ∀ᵐ p ∂volume.restrict R.pts, P (mapSquare x p))
    (hw : ∀ i, WeakChain x K R (f i,g i)) : WeakChain x K R (u,v) := by
  obtain ⟨a,ha,hA⟩ := subseq hf
  obtain ⟨b,hb,hB⟩ := subseq (hg.comp ha.tendsto_atTop)
  unfold WeakChain at hw ⊢
  filter_upwards [ht _ hA,ae_restrict_of_ae hB,ae_all_iff.mpr hw] with p h₁ h₂ h
  constructor
  · apply tendsto_nhds_unique h₂.1
    apply (h₁.1.comp hb.tendsto_atTop).congr'
    exact Eventually.of_forall fun i => (h (a (b i))).1.symm
  · intro z
    apply tendsto_nhds_unique (h₂.2.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=z)))
    apply ((h₁.2.comp hb.tendsto_atTop).inner (𝕜:=ℝ)
      (tendsto_const_nhds (x:=diffSquare x p z))).congr'
    exact Eventually.of_forall fun i => ((h (a (b i))).2 z).symm

end OrbitFactor.Quad.Physical
end Polygon
