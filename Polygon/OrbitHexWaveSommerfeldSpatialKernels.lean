import Polygon.OrbitHexWaveSommerfeldSpatialActs

/-! On a legitimate physical patch the actual masked slab is an integral
operator with the explicitly truncated sector kernel. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate Window Metric
open scoped Classical

variable {W : Slab} {C : Cutoff} {h t δ r : ℝ} {T : Plane → Plane}
  {m : FilterMask} {c : Plane} {K : Body} {A : Operators Ambient}

lemma FilterMask.InBall.square (hm : m.InBall c r) : MemLp m.f 2 volume := by
  refine (memLp_indicator_const 2 measurableSet_closedBall (1:ℝ)
    (Or.inr (isCompact_closedBall c r).measure_lt_top.ne)).of_le m.measurable ?_
  filter_upwards [hm,m.bounded] with x hx hb
  by_cases hy : x ∈ closedBall c r
  · rw [indicator_of_mem hy,norm_one]
    exact hb
  rw [hx (lt_of_not_ge fun hh => hy (mem_closedBall.mpr hh)),norm_zero]
  exact norm_nonneg _

namespace Region

theorem slabKernel_controlled (K : Body) (W : Slab) (C : Cutoff) (h t : ℝ)
    (hd : δ ∈ Ioo 0 π) (hT : Measurable T) (hm : m.InBall c r) (hf : Measurable m.f) :
    Controlled (slabKernel K W C h t δ T m) := by
  obtain ⟨M,hM⟩ := waveKernel_bound W C h t hd hT
  have hi := (isOpen_interior (s:=K.pts)).measurableSet
  refine ⟨?_,(interior K.pts).indicator (fun _ => M),fun y => ‖m.f y‖,
    memLp_indicator_const 2 hi M (Or.inr
      (measure_mono interior_subset |>.trans_lt K.compact.measure_lt_top).ne),
    hm.square.norm,fun x y => ?_⟩
  · have he : Function.uncurry (slabKernel K W C h t δ T m) =
        (Prod.fst ⁻¹' interior K.pts).indicator
          (fun z : Plane × Plane => waveKernel W C h t δ T z.1 z.2 * m.f z.2) := by
      ext1 z
      by_cases hx : z.1 ∈ interior K.pts <;> simp [Function.uncurry,slabKernel,hx]
    rw [he]
    exact ((waveKernel_meas W C h t hd hT).mul (hf.comp measurable_snd)).indicator
      (hi.preimage measurable_fst)
  · by_cases hx : x ∈ interior K.pts
    · rw [slabKernel,indicator_of_mem hx,norm_mul,indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hM x y) (norm_nonneg _)
    simp [slabKernel,hx]

theorem acts_slabKernel (hd : δ ∈ Ioo 0 π) (hT : Measurable T)
    (hm : m.InBall c r) (ha : Represents (slabScalar W C h t δ T m) A)
    (ho : ∀ v, A v ∈ Spectral.closed K) :
    Acts (slabKernel K W C h t δ T m) A := by
  intro v
  filter_upwards [acts_waveKernel hd hT hm ha v,outside (ho v)] with x hx hy
  by_cases hs : x ∈ interior K.pts
  · rw [hx]
    apply integral_congr_ae
    filter_upwards [m.clip_ae v] with y he
    change waveKernel W C h t δ T x y * m.clip v y = _
    rw [he,slabKernel,indicator_of_mem hs,mul_assoc]
  simp [hy hs,slabKernel,hs]

theorem slab_represents (ha : ∃ A, Represents (slabScalar W C h t δ T m) A) :
    Represents (slabScalar W C h t δ T m) (slab W C h t δ T m) := by
  obtain ⟨A,hA⟩ := ha
  rw [slab,hA.realized]
  exact hA

end Region
namespace Window
open Region

theorem Family.kernels {α : Type} [Fintype α] {m : α → FilterMask}
    {δ : α → ℝ} {T : α → Plane → Plane}
    (H : Family K m W h t (fun D i => Region.slab W D h t (δ i) (T i) (m i)))
    (hc : Away C) (hd : ∀ i, δ i ∈ Ioo 0 π) (hT : ∀ i, Measurable (T i))
    (hm : ∀ i, ∃ c r, (m i).InBall c r) (hf : ∀ i, Measurable (m i).f)
    (ha : ∀ i, ∃ A, Represents (slabScalar W C h t (δ i) (T i) (m i)) A) :
    Kernels (fun i => Region.slab W C h t (δ i) (T i) (m i))
      (fun i => slabKernel K W C h t (δ i) (T i) (m i)) := by
  intro i
  obtain ⟨c,r,hb⟩ := hm i
  refine ⟨slabKernel_controlled K W C h t (hd i) (hT i) hb (hf i),
    acts_slabKernel (hd i) (hT i) hb (slab_represents (ha i)) (fun v => ?_)⟩
  dsimp only
  rw [H.slab_eq hc i]
  exact (smooth K W hc h t ((Spectral.closed K).orthogonalProjectionOnto ((m i).multiplier v))).property

end Window
end Polygon.Hexagon.Packet.Spectral
