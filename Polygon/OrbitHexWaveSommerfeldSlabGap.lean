import Polygon.OrbitHexWaveSommerfeldSlabChart

/-! Removing unreachable transitions in a smooth slab. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology Set MeasureTheory Tail Tail.Fan Transfer NormalForm.Cone OrbitMark OrbitFactor

variable {K : Body} {C D : Cutoff} {W : Slab} {m n : FilterMask} {R : ℝ}

theorem Gap.smooth_zero (g : Gap m n R) (hw : W.hi < R)
    (K : Body) (hc : Away C) (h t : ℝ) :
    m.op K * Window.smooth K W hc h t * n.op K = 0 := by
  ext1 v
  change m.op K (Window.smooth K W hc h t (n.op K v)) = 0
  rw [Window.smooth,Window.filtered_apply,
    ← (m.op K).integral_comp_comm
      (Window.filtered_integrable K (Window.envelope_integrable W hc h t) h t (n.op K v))]
  apply integral_eq_zero_of_ae
  filter_upwards with τ
  rw [map_smul]
  by_cases hu : t+2*π*h*τ ∈ Ioc W.lo W.hi
  · have h₀ := W.pos.trans hu.1
    rw [g.cosine (t:=t+2*π*h*τ) K (by rw [abs_of_pos h₀]; exact hu.2.trans_lt hw),smul_zero]
    rfl
  rw [Window.envelope,Window.gate,indicator_of_notMem hu,mul_zero,zero_smul]
  rfl

namespace Charts
variable {p : space 6} {h ρ t : ℝ} {A : Layout}

theorem Layout.Valid.slab_separated (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hw : W.hi < 2*ρ)
    (hc : Away C) (hd : Away D) (hh : 0 < h) {i j : Fin A.count}
    (hu : W.hi < R) (g : Gap (A.m i) (A.m j) R) :
    A.slab p W C h t i * A.slab p W D h t j = 0 := by
  rw [H.slab_eq N hw hc hh,H.slab_eq N hw hd hh,padded_cut,padded_cut,
    padded_product,← mul_assoc,mul_assoc (Window.smooth K W hc h t),
    mul_assoc (Window.smooth K W hc h t),g.smooth_zero hu K hd h t,mul_zero]
  ext1 x
  rw [padded_apply]
  rfl

end Charts
end Polygon.Hexagon.Packet.Spectral

