import Polygon.OrbitSpatialCoherentConjugate

/-! # Pointwise tests for the kernel and its adjoint, with opposite packet momenta -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}


open Coherent
open scoped ComplexConjugate
variable {G : Coherent.Profile} {h b a κ T M q : ℝ} {hh : 0 < h}
    {p ξ y : Plane} {K : Body} {F : Layout N} {j : Fin F.count}
    {u : FilterMask} {d : ℕ} {f : Plane → ℂ}

omit [NeZero N] in
theorem InitialBound.adjoint (H : InitialBound G h hh p ξ K F j u y b a d M q)
    (hk : κ ∈ Icc b a) (ht : 0 ≤ T)
    (hf : SymbolAt (fun z => (Hexagon.Packet.phase (κ*dist z y/h))⁻¹ * f z)
      d T (F.supports j ∩ interior K.pts)) :
    ‖∫ z in interior K.pts, conj (f z) *
      reject (F.m j) u ((G.dilate hh).scaled h p ξ) z‖ ≤ M*T*h^q*Coherent.weight ξ := by
  refine le_trans (le_of_eq ?_) (H κ hk _ T ht hf.conjugate)
  apply congrArg norm
  unfold Coherent.Profile.tested
  apply integral_congr_ae
  filter_upwards with z
  rw [neg_mul,neg_div,←phase_flip,←map_mul,mul_right_comm _ (f z),
    inv_mul_cancel₀ (show Hexagon.Packet.phase (κ*dist z y/h) ≠ 0 from Complex.exp_ne_zero _),
    one_mul]

theorem InitialBound.direct (H : InitialBound G.reverse h hh p (-ξ) K F j u y b a d M q)
    {z : space N} {e : Fin N} {B α : ℝ} {J : ℕ → ℝ}
    (hs : F.Smooth) (hu : Shear.Billiard.Angular.Screen z e B α J u)
    (hk : κ ∈ Icc b a) (ht : 0 ≤ T)
    (hf : SymbolAt (fun w => (Hexagon.Packet.phase (κ*dist w y/h))⁻¹ * f w)
      d T (F.supports j ∩ interior K.pts)) :
    ‖∫ w in interior K.pts, f w *
      reject (F.m j) u ((G.dilate hh).scaled h p ξ) w‖ ≤ M*T*h^q*Coherent.weight ξ := by
  have he := H.adjoint hk ht hf
  rw [show Coherent.weight (-ξ) = Coherent.weight ξ by simp [Coherent.weight]] at he
  refine le_trans (le_of_eq ?_) he
  rw [← Complex.norm_conj,←integral_conj]
  apply congrArg norm
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (μ:=volume) (G.reverse_reject hh hs hu j p ξ)] with w hw
  rw [map_mul,hw]

end Polygon.Transfer.NormalForm.Sectors.Mesh
