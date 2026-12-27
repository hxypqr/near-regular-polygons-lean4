import Polygon.OrbitRecoverSwitch
import Polygon.OrbitRecoverLift
import Polygon.OrbitStageAdvance

/-! # Comparison with an arbitrary folded point in a chart at the sample -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical Fin.CommRing
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}
open Shear Shear.Billiard Ray
open HexCurve (glue)

namespace FamilyCurve
open Unfold Coherent.Moving
variable {x y v : Plane} {a b c s t : ℝ} {f : ℝ → Plane}
    {u l : List (Fin n)} {M : Leg n} {m₀ : Option (Fin n)}

lemma folded_body (hc : diskChart 0 R x c m₀) (hy : y ∈ ball x c) :
    foldSite 0 y m₀ ∈ R.pts := by
  cases m₀ with
  | none => exact interior_subset (hc hy)
  | some i =>
    obtain ⟨_,_,_,h⟩ := hc
    rw [foldSite]
    split
    · exact (h y hy).1.mpr (by assumption)
    exact interior_subset ((h y hy).2.2.1.mpr (not_le.mp (by assumption)))

theorem Along.visit (hf : Along R M f) (hn : 3 ≤ n) (hR : Regular n R)
    (h₁ : Contacts 0 (tip M.start) x u s) (h₂ : Contacts 0 x (tip M.finish) l t)
    (he : M.length 0 = s+t)
    (ht : Path.iso 0 (u++l) (tip M.finish) - tip M.start = outgoing M)
    (hw : ∀ i, m₀ = some i → x ∈ edge 0 i) (hc : diskChart 0 R x c m₀) (hy : y ∈ ball x c)
    (hx : Path.iso 0 u x = line (tip M.start) (outgoing M) (s/M.length 0))
    (hz : Path.iso 0 u y = line (tip M.start) (outgoing M) (a/M.length 0)) :
    a ∈ Icc 0 (M.length 0) ∧ f a = foldSite 0 y m₀ := by
  have H := regular hn hR
  have hd : dist (tip M.start) (Path.iso 0 (u++l) (tip M.finish)) = s+t := by
    rw [dist_comm,dist_eq_norm,ht,←he]
    rfl
  let z := foldSite 0 y m₀
  let Q := fun p => p = z ∨ ∃ i : Fin n, x ∈ edge 0 i ∧ p = reflectSide i 0 z
  have hq : Q y := by
    dsimp only [Q,z]
    cases m₀ with
    | none => exact .inl rfl
    | some i =>
      rw [foldSite]
      split
      · exact .inl rfl
      exact .inr ⟨i,hw i rfl,(bounce_twice _ _ _).symm⟩
  have hr : ∀ i : Fin n, x ∈ edge 0 i → ∀ y, Q y → Q (reflectSide i 0 y) := by
    rintro i hi p (rfl|⟨j,hj,rfl⟩)
    · exact .inr ⟨i,hi,rfl⟩
    have hij : i = j := H.table.unique hi hj
    subst j
    exact .inl (bounce_twice _ _ _)
  obtain ⟨u',l',h₁',h₂',hs,hev,hx',y',hy',he'⟩ := Contacts.split_lift h₁ h₂ hd hq hr
  have hm : M.word = u'++l' := Contacts.physical_word H (hf.trajectory hn hR)
    (h₁'.append h₂') hs (by rw [hev];exact hd) (by rw [hev];exact ht)
  rcases hy' with rfl|⟨i,hi,rfl⟩
  · exact hf.through hn hR (folded_body hc hy) hm (he'.trans hz)
  obtain ⟨u'',l'',hh,hh'⟩ := hf.switch hn hR hi hm (hx'.trans hx)
  exact hf.through hn hR (folded_body hc hy) hh ((hh' _).trans (he'.trans hz))

end FamilyCurve
end Polygon.Transfer.NormalForm.Sectors
