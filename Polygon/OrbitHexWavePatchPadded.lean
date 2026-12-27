import Polygon.OrbitHexWavePatchBall

/-! The two propagators are compared after zero extension in a single
operator space. Multipliers may be merely measurable contractions. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open scoped Classical
open Real Filter Topology MeasureTheory Metric Set Tail Transfer

def padded (K : Body) (T : Operators (Mass K)) : Operators Ambient :=
  (closed K).subtypeL.comp (T.comp (closed K).orthogonalProjectionOnto)

def FilterMask.InBall (m : FilterMask) (c : Plane) (r : ℝ) : Prop :=
  ∀ᵐ x ∂volume, r < dist x c → m.f x = 0

variable {K Q : Body} {c : Plane} {R r t δ : ℝ} {m : FilterMask}

lemma padded_apply (K : Body) (T : Operators (Mass K)) (v : Ambient) :
    padded K T v = (T ((closed K).orthogonalProjectionOnto v)).val := rfl

lemma padded_bound (K : Body) (T : Operators (Mass K)) : ‖padded K T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (padded K T) (norm_nonneg T)
  intro v
  rw [padded_apply]
  exact (T.le_opNorm ((closed K).orthogonalProjectionOnto v)).trans (mul_le_mul_of_nonneg_left
    ((closed K).norm_orthogonalProjectionOnto_apply_le v) (norm_nonneg T))

lemma projected_ae (K : Body) (x : Ambient) :
    ∀ᵐ p ∂volume, ((closed K).orthogonalProjectionOnto x).val p =
      if p ∈ interior K.pts then x p else 0 := by
  have hh := orthogonal_ae (Submodule.sub_starProjection_mem_orthogonal (K:=closed K) x)
  filter_upwards [hh,Lp.coeFn_sub x ((closed K).starProjection x),
    outside ((closed K).orthogonalProjectionOnto x).property] with p hp hq ho
  by_cases h : p ∈ interior K.pts
  · rw [if_pos h]
    have hz := hp h
    rw [hq,Pi.sub_apply,sub_eq_zero] at hz
    exact hz.symm
  rw [if_neg h]
  exact ho h

lemma Agreement.mask (g : Agreement K Q c R) (hm : m.InBall c r) (hr : r < R)
    (v : Ambient) :
    LocalData ((closed K).orthogonalProjectionOnto (m.multiplier v)) c r ∧
    ((closed Q).orthogonalProjectionOnto (m.multiplier v)).val =
      ((closed K).orthogonalProjectionOnto (m.multiplier v)).val := by
  have he : ∀ᵐ p ∂volume, r < dist p c → (m.multiplier v) p = 0 := by
    filter_upwards [hm,m.clip_ae v] with p hp hq hu
    exact hq.trans (by rw [hp hu,zero_mul])
  constructor
  · filter_upwards [he,projected_ae K (m.multiplier v)] with p hp hq hu
    rw [hq,hp hu,ite_self]
  apply Lp.ext
  filter_upwards [he,projected_ae Q (m.multiplier v),projected_ae K (m.multiplier v)]
    with p hp hq hk
  rw [hq,hk]
  by_cases h : r < dist p c
  · rw [hp h,ite_self,ite_self]
  simp only [g p ((le_of_not_gt h).trans_lt hr)]

theorem Agreement.padded_cosine (g : Agreement K Q c R) (hm : m.InBall c r)
    (hr : 0 < r) (ht : r+|t| < R) :
    padded K (doubleCos K t) * m.multiplier = padded Q (doubleCos Q t) * m.multiplier := by
  ext1 v
  obtain ⟨hv,hy⟩ := g.mask hm (by linarith [abs_nonneg t]) v
  exact g.cosine hr ht hv hy

theorem Agreement.padded_local (g : Agreement K Q c R) (hm : m.InBall c r)
    (hr : 0 < r) (hd : 0 < δ) (ht : r+(|t|+δ) ≤ R) {C : Cutoff} (hc : Away C) (h : ℝ) :
    padded K (localCos K hc t h δ) * m.multiplier =
      padded Q (localCos Q hc t h δ) * m.multiplier := by
  ext1 v
  obtain ⟨hv,hy⟩ := g.mask hm (by linarith [abs_nonneg t]) v
  exact g.localCos_eq hr ht hv hy hc h

end Polygon.Hexagon.Packet.Spectral
