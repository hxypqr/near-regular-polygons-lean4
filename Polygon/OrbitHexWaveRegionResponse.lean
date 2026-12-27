import Polygon.OrbitHexWaveRegionUnique
import Polygon.OrbitHexWaveRegionSector

/-! Heat characterization of the unbounded propagator. Bounded, continuous
and even time signals are uniquely determined by their Gaussian averages.
This applies to the standard planar sectors in moving physical coordinates. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology MeasureTheory Metric Set Tail Transfer Weierstrass
open Tail.Fan OrbitMark OrbitFactor

def Response (J : ℝ → Plane → Plane → ℝ) (m : FilterMask) (v : Ambient)
    (F : ℝ → Ambient) : Prop :=
  Continuous F ∧ (∀ t, F |t| = F t) ∧ (∃ B : ℝ, ∀ t, ‖F t‖ ≤ B) ∧
    ∀ a : ℝ, 0 < a → ∀ᵐ x ∂volume, (∫ t, coeff a t • F t) x =
      ∫ y, (J a x y : ℂ) * (m.multiplier v) y

variable {J : ℝ → Plane → Plane → ℝ} {m : FilterMask} {v : Ambient}
  {F G : ℝ → Ambient} {c : Plane} {r δ : ℝ}

theorem Response.unique (hF : Response J m v F) (hG : Response J m v G) : F = G := by
  obtain ⟨fc,fe,⟨_,fb⟩,fa⟩ := hF
  obtain ⟨gc,ge,⟨_,gb⟩,ga⟩ := hG
  refine same_signal fc fe fb gc ge gb (fun a ha => Lp.ext ?_)
  filter_upwards [fa a ha,ga a ha] with x hx hx' using hx.trans hx'.symm

variable (S : Region) (hm : m.InBall c r) (hr : 0 < r)

lemma wave_abs (S : Region) (hm : m.InBall c r) (hr : 0 < r) (t : ℝ) :
    S.wave m |t| = S.wave m t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  obtain ⟨n,hn⟩ := (S.stabilize hm hr |t|).exists
  rw [hn |t| (by rw [abs_abs]),hn t le_rfl,abs_of_nonpos ht,
    doubleCos,doubleCos,neg_neg,add_comm]

include hm hr in
lemma response (v : Ambient) : Response S.kernel m v (fun t => S.wave m t v) :=
  ⟨S.wave_strong hm hr v,fun t => DFunLike.congr_fun (S.wave_abs hm hr t) v,
    ⟨_,fun t => S.wave_bound hm hr t v⟩, fun _ ha => S.heat_identity hm hr ha v⟩

include hm hr in
theorem unique_response (v : Ambient) : ∃! F : ℝ → Ambient, Response S.kernel m v F :=
  ⟨_,S.response hm hr v, fun _ hF => hF.unique (S.response hm hr v)⟩

def model (p : space 6) (i : Fin 6) (a : ℝ) (x y : Plane) : ℝ :=
  CornerRate.Sector.kernel (delta p i) a (identify p i x) (identify p i y)

variable {p : space 6} {K : Body} (N : Tail.Fan.NormalData K p)

include hm hr N in
theorem sector_response (i : Fin 6) (v : Ambient) :
    Response (model p i) m v (fun t => (sector (displaced p) i).wave m t v) := by
  have h := (sector (displaced p) i).response hm hr v
  rw [show model p i = (sector (displaced p) i).kernel by
    funext a x y;exact (sector_kernel N i a x y).symm]
  exact h

include hm hr N in
theorem sector_window {i : Fin 6} (hF : Response (model p i) m v F)
    (hd : 0 < δ) {D : Cutoff} (hD : Away D) (h t : ℝ) :
    (sector (displaced p) i).window m hD h δ t v =
      ∫ τ in near h δ, signal hD τ • F (t + 2*π*h*τ) := by
  rw [hF.unique (sector_response hm hr N i v)]
  exact (sector (displaced p) i).window_formula hm hr hd hD h t v

end Polygon.Hexagon.Packet.Spectral.Region
