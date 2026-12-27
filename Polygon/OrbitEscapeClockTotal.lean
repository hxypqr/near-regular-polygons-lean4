import Polygon.OrbitEscapeClockSwitch
import Polygon.OrbitEscapeClockTransport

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
open Stage Coherent.Moving
variable {ℓ η : ℝ} {ρ : Accuracy P} {p : Spot Y Z ℓ η ρ S w}
    (W : Walls Y S w p.center p.free m)
    {l' : Fin (S.degree+1) → Beam.Image}
    (I : Mesh.Seed P S (Y.A.edge ∘ w) p.center l)
    (I' : Mesh.Seed P S (Y.A.edge ∘ w) p.center l')

lemma inside (hm : Sheet p m) (j) (hj : m j = none) : p.center j ∈ interior R.pts := by
  have h := hm.2.self_of_nhds j
  rw [hj,diskChart,regular_zero hn hR] at h
  exact h (mem_ball_self (by linarith [Y.positive,p.short.1,p.margin]))

include I I' in
theorem transitive (hm : Sheet p m) : l' ∈ copies W l := by
  obtain ⟨a,ha⟩ := I.corner
  let U := chosen m l l' a
  let A := Classical.choice (W.change U.property)
  let K := A.seed W I p.cl p.high p.pos p.reference
  refine Finset.mem_image.mpr ⟨U,Finset.mem_univ _,?_⟩
  have h (d : ℕ) (hd : d < S.degree+1) : A.label l (a+↑d) = l' (a+↑d) := by
    induction d with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      exact corner_unique K I' a (Finset.mem_compl.mp ha)
    | succ d ih =>
      let j := a+↑(d+1)
      by_cases hj : j ∈ p.free
      · have hp : A.label l (previous j) = l' (previous j) := by
          rw [previous_sub,show j = a + ↑d + 1 by simp [j,←add_assoc],add_sub_cancel_right]
          exact ih (by omega)
        apply endpoint_inj (W.endpoints j) (K.G.direct j (Finset.notMem_compl.mpr hj))
          (I'.G.direct j (Finset.notMem_compl.mpr hj)) _
          (outgoing K I' j hj hp)
        by_cases h : m j = none
        · exact Or.inl (inside hm _ h)
        exact Or.inr (sign_at a A d hd h)
      exact corner_unique K I' j hj
  funext j
  have he := h (j-a).val (j-a).isLt
  rw [Fin.cast_val_eq_self,add_sub_cancel] at he
  exact he

include I W in
theorem sum_integral (hm : Sheet p m) (F : Mobile Y Z) (hf : ∀ i, ¬Y.nearTip ℓ (w i)) :
    ∑ j ∈ p.sheet, mass p F m j = ∫ t, F.gateProduct ℓ 0 (sites p m I t) w := by
  rw [← copies_integral W F I hf]
  symm
  apply Finset.sum_subset (copy_subset W I)
  intro j _ hj
  exact dif_neg (fun h => hj (transitive W I h hm))

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold
