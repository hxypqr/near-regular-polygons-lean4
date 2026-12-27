import Polygon.OrbitEscapeClockGate

/-! # Reflection copies of aligned sheets on a common axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Shear.Billiard.Angular CornerPlan Mesh Metric
open scoped Classical ContDiff Fin.CommRing
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J U V : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

namespace Clock
open Stage
variable {ℓ η : ℝ} {ρ : Accuracy P} {p : Spot Y Z ℓ η ρ S w}
    (W : Walls Y S w p.center p.free m)
    (F : Mobile Y Z) (I : Mesh.Seed P S (Y.A.edge ∘ w) p.center l)

def branch (W : Walls Y S w p.center p.free m) (l : Fin (S.degree+1) → Beam.Image)
    (U : ↥(Seam.seams m).powerset) :=
  (Classical.choice (W.change U.property)).label l

def copies (W : Walls Y S w p.center p.free m) (l : Fin (S.degree+1) → Beam.Image) :=
  Finset.univ.image (branch W l)

include I in
lemma branch_inj : Function.Injective (branch W l) := by
  intro U V huv
  obtain ⟨j,hj⟩ := I.corner
  exact Subtype.ext (Change.distinct (l:=l) (Classical.choice (W.change U.property))
    (Classical.choice (W.change V.property)) U.property V.property
    ⟨j,(W.clear _ (Finset.mem_compl.mp hj)).2⟩ huv)

include I in
lemma copy_count : (copies W l).card = 2 ^ (Seam.seams m).card := by
  rw [copies,Finset.card_image_of_injective _ (branch_inj W I),Finset.card_univ,
    Fintype.card_coe,Finset.card_powerset]

include W I in
lemma same {l'} (hl' : l' ∈ copies W l) :
    ∃ I' : Mesh.Seed P S (Y.A.edge ∘ w) p.center l',
      I'.clock F rfl m = I.clock F rfl m ∧ sites p m I' = sites p m I := by
  obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hl'
  let A := Classical.choice (W.change U.property)
  let I' := A.seed W I p.cl p.high p.pos p.reference
  refine ⟨I',A.same_clock W I F I',?_⟩
  funext t j
  change foldSite 0 ((CornerPlan.plan _ _ _ (A.relabel I.hl)).arriveAt (fun _ => t) j)
    (m j) = foldSite 0 (I.G.arriveAt (fun _ => t) j) (m j)
  rw [A.axis W I.hl,W.fold]

include W I in
lemma copy_subset : copies W l ⊆ p.sheet := by
  intro l' hl'
  obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hl'
  exact (Classical.choice (W.change U.property)).relabel I.hl

include I in
theorem copies_integral (hf : ∀ i, ¬Y.nearTip ℓ (w i)) :
    ∑ l' ∈ copies W l, mass p F m l' = ∫ t, F.gateProduct ℓ 0 (sites p m I t) w := by
  have he (l') (hl' : l' ∈ copies W l) :
      mass p F m l' = weight m * ∫ t, F.gateProduct ℓ 0 (sites p m I t) w := by
    obtain ⟨I',h,_⟩ := same W F I hl'
    rw [mass,dif_pos I',h]
    simp_rw [fun t => value p F m I hf t, integral_const_mul]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,←mul_assoc,weight_eq,
    copy_count W I,Nat.cast_pow,Nat.cast_ofNat,mul_inv_cancel₀ (by positivity),one_mul]

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold
