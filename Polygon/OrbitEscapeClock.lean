import Polygon.OrbitEscapeInvariant
import Polygon.OrbitDensityNative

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

namespace Change
lemma distinct (A : Change Y S w X J m U) (B : Change Y S w X J m V)
    (hU : U ∈ (Seam.seams m).powerset) (hV : V ∈ (Seam.seams m).powerset)
    (h : ∃ j, m j = none) (hl : A.label l = B.label l) : U = V := by
  have same (j) : token U (previous j) * token U j = token V (previous j) * token V j := by
    have hs : Beam.sign (A.perm j (l j)) = Beam.sign (B.perm j (l j)) :=
      congrArg Beam.sign (congrFun hl j)
    rw [A.sign,B.sign] at hs
    exact mul_right_cancel₀ (show Beam.sign (l j) ≠ 0 by unfold Beam.sign; split <;> norm_num) hs
  obtain ⟨a,ha⟩ := h
  have h₀ (W : Finset (Fin (S.degree+1))) (hW : W ∈ (Seam.seams m).powerset) :
      a ∉ W := fun h => (Finset.mem_filter.mp (Finset.mem_powerset.mp hW h)).2 ha
  have hf (d : ℕ) : token U (a+d) = token V (a+d) := by
    induction d with
    | zero => simp [token,h₀ _ hU,h₀ _ hV]
    | succ d ih =>
      rw [Nat.cast_succ,← add_assoc]
      have he := same (a+d+1)
      rw [previous_sub,add_sub_cancel_right,ih] at he
      exact mul_left_cancel₀ (show token V (a+d) ≠ 0 by unfold token;split <;> norm_num) he
  ext j
  have hh := hf (j-a).val
  rw [Fin.cast_val_eq_self,add_sub_cancel] at hh
  unfold token at hh
  split_ifs at hh <;> norm_num at hh <;> tauto

variable (A : Change Y S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) m U)
    (W : Walls Y S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) m)
    (I : Mesh.Seed P S (Y.A.edge ∘ w) X l)

include W in
lemma focus_before (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X) (j) :
    (CornerPlan.plan _ _ _ (A.relabel hl)).before j =
      Seam.move 0 m U j ((CornerPlan.plan _ _ _ hl).before j) := by
  by_cases hj : j ∈ directSet (Y.A.edge ∘ w) (elapsed P S) X
  · have hh (p : Plane) : dist (Seam.move 0 m U j p)
        ((CornerPlan.plan _ _ _ (A.relabel hl)).before j) =
        dist p ((CornerPlan.plan _ _ _ hl).before j) := by
      simp only [CornerPlan.before,CornerPlan.plan,Finset.mem_compl,hj,
        not_true_eq_false,if_false]
      rw [dist_eq_norm,reverse_length,← dist_eq_norm,
        dist_eq_norm p,reverse_length,← dist_eq_norm]
      have he := A.trail_eq j hj _ (direct hl j hj) 0 (X (previous j)) p
      rw [W.fixed U] at he
      exact he
    exact (dist_eq_zero.mp ((hh _).trans (dist_self _))).symm
  simp only [CornerPlan.before,CornerPlan.plan,Finset.mem_compl,if_pos hj]
  exact (A.unchanged _ hj 0 _).2.symm

include W in
lemma focus_after (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X) (j) :
    (CornerPlan.plan _ _ _ (A.relabel hl)).after j =
      Seam.move 0 m U j ((CornerPlan.plan _ _ _ hl).after j) := by
  have hp : previous (j+1) = j := by rw [previous_sub,add_sub_cancel_right]
  by_cases hj : j+1 ∈ directSet (Y.A.edge ∘ w) (elapsed P S) X
  · have hh (p : Plane) : dist ((CornerPlan.plan _ _ _ (A.relabel hl)).after j)
        (Seam.move 0 m U j p) = dist ((CornerPlan.plan _ _ _ hl).after j) p := by
      simp only [CornerPlan.after,CornerPlan.plan,Finset.mem_compl,hj,
        not_true_eq_false,if_false]
      have he := A.trail_eq (j+1) hj _ (direct hl _ hj) 0 p (X (j+1))
      rw [hp,W.fixed U] at he
      exact he
    exact dist_eq_zero.mp ((hh _).trans (dist_self _))
  simp only [CornerPlan.after,CornerPlan.plan,Finset.mem_compl,if_pos hj]
  have he := (A.unchanged _ hj 0 (tip ((Y.A.edge ∘ w) (j+1)+1))).1
  rwa [hp,eq_comm] at he

include W in
lemma move_unit (U : Finset (Fin (S.degree+1))) (j) (q : Plane) (t : ℝ) :
    Seam.move 0 m U j (X j + t • unitDir (X j - q)) =
      X j + t • unitDir (X j - Seam.move 0 m U j q) := by
  have hf := W.fixed U j
  rw [Seam.move] at hf ⊢
  split
  · next hj =>
      rw [if_pos hj] at hf
      have he := iso_diff 0 (m j).toList (X j) q (t * ‖X j - q‖⁻¹)
      have hd := (Path.iso 0 (m j).toList).dist_eq (X j) q
      rw [hf,dist_eq_norm,dist_eq_norm] at hd
      rw [hf,Ray.line,Ray.line] at he
      rw [unitDir,unitDir,smul_smul,smul_smul,hd]
      exact he
  rfl

include W in
lemma axis (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X) (j) (t : ℝ) :
    (CornerPlan.plan _ _ _ (A.relabel hl)).arriveAt (fun _ => t) j =
      Seam.move 0 m U j ((CornerPlan.plan _ _ _ hl).arriveAt (fun _ => t) j) := by
  rw [arriveAt,arriveAt,entering,entering,A.focus_before W]
  exact (move_unit W U j _ t).symm

include W in
lemma aligned (j) :
    (CornerPlan.plan _ _ _ (A.relabel I.hl)).entering j =
      (CornerPlan.plan _ _ _ (A.relabel I.hl)).leaving j := by
  let G := CornerPlan.plan _ _ _ (A.relabel I.hl)
  have h (q : Plane) : -unitDir (X j-q) = unitDir (q-X j) := by
    rw [unitDir,unitDir,← neg_sub (X j) q,norm_neg,smul_neg]
  have he : X j + (1:ℝ) • G.entering j = X j + (1:ℝ) • G.leaving j := by
    change G.arriveAt (fun _ => 1) j = _
    unfold G
    rw [A.axis W I.hl,leaving,A.focus_after W I.hl,← h,smul_neg,← neg_smul,← move_unit W U j]
    rw [arriveAt,I.aligned,leaving,← h,smul_neg,← neg_smul]
  simpa only [one_smul,add_right_inj] using he

include W I in
theorem seed (hc : ∀ j, dist (X j) (Y.A.c (w j)) ≤ P.radius) (h₅ : 5 ≤ n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hx : Reference P ℓ S (Y.A.edge ∘ w) X) :
    Mesh.Seed P S (Y.A.edge ∘ w) X (A.label l) := by
  refine ⟨A.relabel I.hl,?_,A.aligned W I,I.corner,I.room⟩
  exact CornerPlan.located h₅ hℓ hx hc _

end Change

end Polygon.Transfer.NormalForm.Sectors.Unfold
