import Polygon.OrbitHexWaveSommerfeldSpatialTrace
import Polygon.OrbitHexWaveSommerfeldHexagon

/-! Spatial traces of local sectors on the entire plane. The basis may
be chosen before the domain or its deformation. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor
open scoped InnerProductSpace

variable {ι : Type}

def spatialTrace (b : HilbertBasis ι ℂ Ambient) (T : Operators Ambient) : ℂ :=
  ∑' i, ⟪b i,T (b i)⟫_ℂ

lemma padded_product (K : Body) (A B : Operators (Mass K)) :
    padded K A * padded K B = padded K (A*B) := by
  ext1 v
  change padded K A (padded K B v) = _
  rw [padded_apply,padded_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

lemma padded_iterate (K : Body) (A B : Operators (Mass K)) (n : ℕ) :
    (padded K A)^n * padded K B = padded K (A^n*B) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul,one_mul]
  | succ n ih => rw [pow_succ',pow_succ',mul_assoc,ih,padded_product,mul_assoc]

namespace Charts
variable {C D : Cutoff} {K : Body} {p : space 6} {ρ h t : ℝ} {A : Layout}

def Layout.circuit (A : Layout) (p : space 6)
    (hc : Away C) (hd : Away D) (h ρ t : ℝ) (n : ℕ) : Operators Ambient :=
  A.physical p hd h ρ t ^ n * A.physical p hc h ρ 0

theorem Layout.Valid.circuit_sum (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hρ : 0 < ρ) (hh : 0 < h)
    (ht : |t| < ρ) (hc : Away C) (hd : Away D) {n : ℕ} (hn : 4 ≤ n)
    (b : HilbertBasis ι ℂ Ambient) :
    HasSum (fun i => ⟪b i,A.circuit p hc hd h ρ t n (b i)⟫_ℂ)
      (Strict.trace (basis K) (travel K hd h ρ t ^ n * travel K hc h ρ 0)) := by
  simp_rw [Layout.circuit,H.physical N hρ hd h t ht,
    H.physical N hρ hc h 0 (by rwa [abs_zero]),padded_iterate]
  have ha := Window.diagonal K hc h ρ 0
  have hb := Window.power K hd h ρ t n
  rw [Window.trace_eq ha hb]
  refine Window.spatial_sum b ?_ (Window.product_sum ha (Window.absolute hd K hh hρ t hn)).norm
  intro i
  change (travel K hd h ρ t ^ n) (travel K hc h ρ 0 (basis K i)) = _
  rw [ha,map_smul,hb,smul_smul]

end Charts
end Polygon.Hexagon.Packet.Spectral

