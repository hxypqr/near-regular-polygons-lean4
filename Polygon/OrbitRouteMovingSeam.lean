import Polygon.OrbitRouteMovingOverlap

/-! # Both readings of an impact give the same signed odd image -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {x y p : Plane}
    {l r : ℝ} {i j : Option (Fin n)} {f : Ambient}

lemma pull_mul (e u : Plane ≃ᵢ Plane) (f : Ambient) :
    Region.pull (e*u) f = Region.pull u (Region.pull e f) := by
  apply Lp.ext
  filter_upwards [Region.pull_ae (e*u) f,Region.pull_ae u (Region.pull e f),
    (Region.preserving u).quasiMeasurePreserving.ae (Region.pull_ae e f)] with p h₁ h₂ h₃
  exact h₁.trans (h₃.symm.trans h₂.symm)

lemma pull_last (z : space n) (w : List (Fin n)) (a : Fin n) (f : Ambient) :
    Region.pull (Path.iso z (w++[a])) f =
      Region.pull (Path.mirrorIso z a) (Region.pull (Path.iso z w) f) := by
  rw [Path.iso_append,pull_mul,show Path.iso z [a] = Path.mirrorIso z a by
    rw [Path.iso,Path.iso,mul_one]]

lemma image_flip (z : space n) (a : Fin n) (f : Ambient) :
    imageWave z (some a) (Region.pull (Path.mirrorIso z a) f) = -imageWave z (some a) f := by
  let e := Path.mirrorIso z a
  have he : e.symm = e := rfl
  change Region.pull e f - Region.pull e (Region.pull e f) = -(f - Region.pull e f)
  have ht := Region.pull_inverse e f
  rw [he] at ht
  rw [ht,neg_sub]

lemma fold_flip (K : Body) (z : space n) (a : Fin n) (f : Ambient) :
    fold (room K) z (some a) (Region.pull (Path.mirrorIso z a) f) =
      -fold (room K) z (some a) f := by
  rw [←projected_image,image_flip,map_neg,←projected_image]
  rfl

/-- The parity of the development counts all reflections before the
current chart, with either reading allowed at an exact impact. -/
def view (K : Body) (z : space n) (w : List (Fin n)) (i : Option (Fin n)) (f : Ambient) :=
  (-1:ℂ)^w.length • fold (room K) z i (Region.pull (Path.iso z w) f)

theorem view_flip (H : Arena z K) (hi : diskChart z K x l i)
    {a : Fin n} (hp : p ∈ edge z a) (hx : p ∈ ball x l)
    (w : List (Fin n)) (f : Ambient) :
    view K z (w++[a]) i f = view K z w i f := by
  rw [hi.label H hp hx,view,view,pull_last,fold_flip,List.length_append,List.length_singleton,
    pow_succ,mul_neg_one,neg_smul,smul_neg,neg_neg]

theorem view_overlap (H : Arena z K) (hi : diskChart z K x l i)
    (hj : diskChart z K y r j) (hp : p ∈ K.pts)
    (hx : p ∈ ball x l) (hy : p ∈ ball y r)
    (w : List (Fin n))
    (hf : ∀ᵐ u ∂volume, f (Path.iso z w u) ≠ 0 → u ∈ ball x l ∩ ball y r) :
    view K z w i f = view K z w j f := by
  unfold view
  congr 1
  apply fold_overlap H hi hj hp hx hy
  filter_upwards [hf,Region.pull_ae (Path.iso z w) f] with u hu he
  rw [he]
  exact hu

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

