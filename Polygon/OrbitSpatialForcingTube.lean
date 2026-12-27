import Polygon.OrbitSpatialForcingImage
import Polygon.OrbitSpatialWaveTubeFields
import Polygon.OrbitRouteMovingMatch

/-! # A supported planar jet gives a physical jet in either kind of flat disk -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

variable {U A : ℝ → Ambient}

theorem TubeJet.both (h : TubeJet u a t x r ε) :
    (∀ᵐ q ∂volume, (u t) q ≠ 0 → dist q x < r) ∧
    (∀ᵐ q ∂volume, (a t) q ≠ 0 → dist q x < r) := by
  obtain ⟨φ,_,_,_,_,hs,he,_,_,_,_,hv⟩ := h
  constructor
  · filter_upwards [he] with p hp hne
    rw [hp] at hne
    exact mem_ball.mp (hs hne)
  filter_upwards [hv] with p hp hne
  exact mem_ball.mp (by_contra fun hh => hne (hp hh))

theorem TubeJet.in_disk (h : TubeJet u a t (Path.iso z w y) r ε)
    (hi : diskChart z K y R i) (hr : r ≤ R)
    (he : ∀ᶠ s in 𝓝 t, U s = view K z w i (u s) ∧ A s = view K z w i (a s)) :
    DiskJet z K U A t ε := by
  obtain ⟨φ,b,c,hφ,hc,hs,hu,hb,hd,ha,hn,_⟩ := h
  let σ := (-1:ℂ)^w.length
  let g := Path.iso z w
  let F := developed σ g
  refine ⟨y,R,i,fun q => σ * φ (g q),F ∘ u,F ∘ a,F b,F c,hi,signed_smooth hφ σ g,
    signed_compact hc σ g,?_,developed_ae σ g hu,?_,developed_deriv σ g hd,?_,?_,?_⟩
  · intro p hp
    have hm : φ (g p) ≠ 0 := fun e => hp (by simp [e])
    have hg : dist (g p) (g y) < r := mem_ball.mp (hs hm)
    rw [IsometryEquiv.dist_eq] at hg
    exact mem_ball.mpr (hg.trans_le hr)
  · filter_upwards [developed_ae σ g hb] with p hp
    exact hp.trans (signed_lapC hφ hc σ g p).symm
  · rw [← map_add]
    exact developed_deriv _ _ ha
  · rw [show F = developed σ g from rfl,developed_norm (by simp [σ])]
    exact hn
  filter_upwards [he] with s hs'
  simpa only [view,F,developed,smul_apply,Function.comp_apply,map_smul,σ,g] using hs'

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
