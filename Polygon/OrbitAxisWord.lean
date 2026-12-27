import Polygon.OrbitAxisFront
import Polygon.OrbitRouteMatched

/-! # Reflection words and measured angular factors of a sampled axis

We keep the actual source-image choices of the direct links. Their
parity is exactly that of the arm obtained by concatenating them. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

open Hexagon.Packet Cone Cone.Slab CornerRate OrbitMark Shear Shear.Billiard

def pathPrefix (G : CornerPlan e T X) (i : Fin (k+1)) : ℕ → List (Fin n)
  | 0 => []
  | d+1 => G.pathPrefix i d ++ developments e G.image (i + (d:Fin (k+1)) + 1)

def hitsAt (G : CornerPlan e T X) (i : Fin (k+1)) : ℕ :=
  if i ∈ G.cuts then 0 else (developments e G.image i).length

def angular (e : Fin (k+1) → Fin n) (X : Fin (k+1) → Plane) (i : Fin (k+1)) : ℝ :=
  leading (readings (e i) (X (previous i)) (X i) 0 false).1 -
  leading (readings (e i) (X (previous i)) (X i) 0 true).1

def factors (G : CornerPlan e T X) (i : Fin (k+1)) : ℝ :=
  (-1:ℝ)^G.hitsAt i * (if i ∈ G.cuts then angular e X i else 1)

lemma direct_sign (G : CornerPlan e T X) {i : Fin (k+1)} (hi : i ∉ G.cuts) :
    (G.factors i : ℂ) = Beam.sign (G.image i) := by
  simp only [factors,hitsAt,if_neg hi,developments,List.length_reverse,Beam.sign,imageWord]
  split_ifs <;> norm_num

lemma angle_value (G : CornerPlan e T X) {i : Fin (k+1)} (hi : i ∈ G.cuts) :
    G.factors i = angular e X i := by simp [factors,hitsAt,hi]

variable {r : ℕ} [NeZero r] (hc : G.cuts.card = r)

def pathWord (i : Fin r) := G.pathPrefix (atSlot hc i) (between hc i)

lemma pathPrefix_length (i : Fin r) (d : ℕ) (hd : d ≤ between hc i) :
    ((G.pathPrefix (atSlot hc i) d).length:ℝ) =
      ∑ j ∈ Finset.range d, (G.hitsAt (atSlot hc i + (j:Fin (k+1)) + 1):ℝ) := by
  induction d with
  | zero => simp [pathPrefix]
  | succ d ih =>
    rw [pathPrefix,List.length_append,Nat.cast_add,ih (Nat.le_of_succ_le hd),Finset.sum_range_succ,
      hitsAt,if_neg (no_intermediate hc i d hd)]

lemma pathWord_hits : ∑ i, (pathWord hc i).length = ∑ i, G.hitsAt i := by
  have he (i) : ((pathWord hc i).length:ℝ) = charge hc (fun j => G.hitsAt j) i := by
    rw [pathWord,pathPrefix_length hc _ _ le_rfl,charge,Finset.sum_range_succ,CutOrder.arrival,
      hitsAt,if_pos (marked hc _),Nat.cast_zero,add_zero]
  have h := partition hc (fun j => (G.hitsAt j : ℝ))
  simp_rw [←he] at h
  exact_mod_cast h

theorem flux_factors : (∏ i, G.factors i) * (∏ i, (√(length hc i))⁻¹) = flux hc (pathWord hc) := by
  have he : (∏ i ∈ G.cuts, angular e X i) = ∏ j, angular e X (atSlot hc j) := by
    symm
    exact Finset.prod_bij (fun j _ => atSlot hc j) (fun j _ => marked hc j)
      (fun _ _ _ _ h => (at_strict hc).injective h)
      (fun i hi => by obtain ⟨j,hj⟩ := enumerate hc hi; exact ⟨j,Finset.mem_univ _,hj⟩)
      (fun _ _ => rfl)
  simp only [factors,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Finset.prod_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,he,flux,pathWord_hits,div_eq_mul_inv,mul_assoc]
  rfl

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
