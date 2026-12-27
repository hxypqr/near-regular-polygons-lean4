import Polygon.OrbitStageProjection

/-! # Uniqueness of the physical clock along one developed ray tuple -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Shear.Billiard.Angular
open scoped Fin.CommRing
namespace Comparison
variable {T : Fin (k+1) → ℝ} {e : Fin (k+1) → Fin n}
    {V W : Fin (k+1) → Plane} {G : CornerPlan e T V}

def Same (G : CornerPlan e T V) (W : Fin (k+1) → Plane) :=
  ∀ i, (if i ∈ G.cuts then cornerTime 0 (e i) (W (previous i)) (W i)
    else dist (Path.iso 0 (developments e G.image i) (W i)) (W (previous i))) = T i

def travel (G : CornerPlan e T V) (W : Fin (k+1) → Plane) (i : Fin (k+1)) :=
  inner ℝ (G.entering i) (W i - V i)

lemma step (hG : G.Located R) (ha : ∀ i, G.entering i = G.leaving i)
    (h : Same G W) (i : Fin (k+1)) :
    travel G W i ≤ travel G W (previous i) ∧
      (travel G W i = travel G W (previous i) →
        if i ∈ G.cuts then W i = V i + travel G W i • G.entering i
        else dist (W i) (V i) = dist (W (previous i)) (V (previous i))) := by
  have hp : previous i + 1 = i := by rw [previous_sub,sub_add_cancel]
  have hi := h i
  by_cases hc : i ∈ G.cuts
  · rw [if_pos hc] at hi ⊢
    rw [show G.entering i = unitDir (V i - tip (e i+1)) by rw [entering,before,if_pos hc]]
    apply corner _ (hG.off _ _) (hG.off _ _) (hi.trans (G.corner i hc).symm)
    · rw [travel,ha,leaving,after,hp,if_pos hc]
    rw [travel,entering,before,if_pos hc]
  rw [if_neg hc] at hi ⊢
  let A := Path.iso 0 (developments e G.image i)
  have he : G.before i = A.symm (V (previous i)) := by
    rw [before,if_neg hc,Path.iso_reverse]
    rfl
  have hu : V i ≠ A.symm (V (previous i)) := he ▸ hG.ne_before i
  have h₁ : dist (W i) (A.symm (W (previous i))) = dist (V i) (A.symm (V (previous i))) := by
    rw [←A.dist_eq (W i),←A.dist_eq (V i),A.apply_symm_apply,A.apply_symm_apply]
    exact hi.trans (hG.direct_time i hc).symm
  have hx : travel G W (previous i) =
      inner ℝ (unitDir (V i - A.symm (V (previous i))))
        (A.symm (W (previous i)) - A.symm (V (previous i))) := by
    rw [from_start,travel,ha,leaving,after,hp,if_neg hc]
  have hy : travel G W i = inner ℝ (unitDir (V i - A.symm (V (previous i)))) (W i - V i) := by
    rw [travel,entering,he]
  simpa only [A.symm.dist_eq] using direct hu h₁ hx hy

lemma descends (f : Fin (k+1) → ℝ) (h : ∀ i, f i ≤ f (previous i)) (i j) :
    f i ≤ f j := by
  have hn (a : ℕ) : f (j+(a:Fin (k+1))) ≤ f j := by
    induction a with
    | zero => simp
    | succ a ih =>
      apply (h _).trans
      rw [previous_sub,Nat.cast_add,Nat.cast_one,←add_assoc,add_sub_cancel_right]
      exact ih
  simpa using hn (i-j).val

lemma identity {x y u : Plane} {a : ℝ} (hu : ‖u‖ = 1)
    (hd : dist y x = |a|) (hp : inner ℝ u (y-x) = a) :
    y = x + a • u := by
  have he : y-x = a • u := by
    rw [dist_eq_norm] at hd
    rw [←sub_eq_zero,←norm_eq_zero,←sq_eq_zero_iff,norm_sub_sq_real,
      real_inner_smul_right,real_inner_comm,hp,hd,norm_smul,hu,mul_one,
      Real.norm_eq_abs,sq_abs]
    ring
  rw [←he]
  abel


theorem shift (hG : G.Located R) (ha : ∀ i, G.entering i = G.leaving i)
    (hc : G.cuts.Nonempty) (h : Same G W) :
    ∃ t : ℝ, W = G.arriveAt (fun _ => t) ∧ ∀ i, dist (W i) (V i) = |t| := by
  obtain ⟨j,hj⟩ := hc
  let t := travel G W j
  have hm (i) := (step hG ha h i).1
  have he (i) : travel G W i = t := le_antisymm (descends _ hm i j) (descends _ hm j i)
  have h₁ (i) := (step hG ha h i).2 ((he i).trans (he _).symm)
  have hu (i) : ‖G.entering i‖ = 1 := unit_norm (sub_ne_zero.mpr (hG.ne_before i))
  have H (i) (hi : i ∈ G.cuts) : dist (W i) (V i) = |t| := by
    have h₂ := h₁ i
    rw [if_pos hi,he i] at h₂
    rw [h₂,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs]
  have hv (a : ℕ) : dist (W (j+(a:Fin (k+1)))) (V (j+(a:Fin (k+1)))) = |t| := by
    induction a with
    | zero => simpa using H j hj
    | succ a ih =>
      by_cases hi : j+((↑(a+1)):Fin (k+1)) ∈ G.cuts
      · exact H _ hi
      have h₀ := h₁ (j+((↑(a+1)):Fin (k+1)))
      rw [if_neg hi] at h₀
      exact h₀.trans (by rw [previous_sub,Nat.cast_add,Nat.cast_one,←add_assoc,add_sub_cancel_right];exact ih)
  have hd (i : Fin (k+1)) : dist (W i) (V i) = |t| := by simpa using hv (i-j).val
  exact ⟨t,funext fun i => identity (hu i) (hd i) (he i),hd⟩

end Comparison

end Stage
end Polygon.Transfer.NormalForm.Sectors
