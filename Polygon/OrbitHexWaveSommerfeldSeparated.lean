import Polygon.OrbitHexWaveSommerfeldWord
import Polygon.OrbitHexWaveSpaceTime

/-! A gap in the spatial masks kills a non-propagating pair exactly. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Tail Tail.Fan Transfer OrbitMark OrbitFactor Window

lemma padded_cut (K : Body) (T : Operators (Mass K)) (m : FilterMask) :
    padded K T * m.multiplier = padded K (T * m.op K) := by
  classical
  ext1 v
  let w := (closed K).orthogonalProjectionOnto v
  have he : (closed K).orthogonalProjectionOnto (m.multiplier v) = m.op K w := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [projected_ae K (m.multiplier v),m.clip_ae v,m.op_ae w,projected_ae K v]
      with x hp hq hs ht
    rw [hp]
    change (if x ∈ interior K.pts then m.clip v x else 0) = includeMass K (m.op K w) x
    rw [hq,hs]
    change _ = m.f x * ((closed K).orthogonalProjectionOnto v).val x
    rw [ht]
    split <;> simp
  change padded K T (m.multiplier v) = _
  rw [padded_apply,he]
  rfl

lemma Gap.padded {m n : FilterMask} {R : ℝ} (g : Gap m n R)
    (K : Body) {C : Cutoff} (hc : Away C) {δ h t : ℝ} (ht : |t|+δ ≤ R)
    (T : Operators (Mass K)) :
    (padded K T * m.multiplier) * (padded K (travel K hc h δ t) * n.multiplier) = 0 := by
  rw [padded_cut,padded_cut,padded_product,← mul_assoc,mul_assoc T,mul_assoc T,
    travel,g.localCos_zero K hc h ht,mul_zero]
  ext1 x
  rw [padded_apply]
  rfl

namespace Charts
variable {C D : Cutoff} {K : Body} {p : space 6} {ρ h t s : ℝ} {A : Layout}

theorem Layout.Valid.separated (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hρ : 0 < ρ) (ht : |t| < ρ) (hs : |s| < ρ)
    (hc : Away C) (hd : Away D) (h : ℝ) {i j : Fin A.count}
    (hg : Gap (A.m i) (A.m j) (|t|+ρ)) :
    A.patch p hd h ρ s i * A.patch p hc h ρ t j = 0 := by
  rw [H.patch_eq N hρ hs,H.patch_eq N hρ ht]
  exact hg.padded K hc le_rfl _

end Charts
end Polygon.Hexagon.Packet.Spectral

