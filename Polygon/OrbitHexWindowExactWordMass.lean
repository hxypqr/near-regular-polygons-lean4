import Polygon.OrbitHexWindowExactSyncTrace

/-! # Exact slot weights on the registered physical trajectories -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

namespace Synced
variable {E : Finset (Fin (P.n+1))} (A : Synced E S)

def read (X : Fin (P.n+1) → Plane) (i : Fin (S.degree+1)) := X (A.sites i).val

lemma read_continuous : Continuous A.read :=
  continuous_pi fun i => continuous_apply (A.sites i).val

lemma elapsed_next (i : Fin S.degree) :
    ((A.sites i.succ).val.val:ℝ) * P.t =
      ((A.sites i.castSucc).val.val:ℝ) * P.t + elapsed P S i.succ := by
  rw [A.distance_next,elapsed,TimeSlot.instant_eq,Nat.cast_add,add_mul]

lemma elapsed_seam :
    ((A.sites 0).val.val:ℝ) * P.t + L =
      ((A.sites (Fin.last S.degree)).val.val:ℝ) * P.t + elapsed P S 0 := by
  have h := congrArg (fun u : ℕ => (u:ℝ)*P.t) A.distance_seam
  simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,P.duration,elapsed,TimeSlot.instant_eq]
    using h

theorem word_sum (Y : Mesh P) (r : ℝ) (X : Fin (P.n+1) → Plane) :
    ∑ w : Y.SlotWord S, Y.baseWeight r (A.read X) w = Y.labelMass r E X := by
  let e := Equiv.arrowCongr A.sites (Equiv.refl (Fin Y.A.count))
  apply Fintype.sum_equiv e
  intro w
  apply Fintype.prod_equiv A.sites
  intro i
  simp only [read,e,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.symm_apply_apply,
    Equiv.refl_apply]

end Synced

section
variable {j : Fin 12} {P : Subdivision hn hR (baseLength (trials j))}
    {Y : Mesh P} {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

structure HexSamples (P : Subdivision hn hR (baseLength (trials j))) (r : ℝ)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) where
  route : Fin 48 → ℝ → Plane
  physical : ∀ i, HexCurve.Follows R ((Hexagon.Physical.family (trials_pos j)).circuits i)
      (baseLength (trials j)) (route i)
  clear : ∀ i, ∀ t ∈ Icc 0 (baseLength (trials j)), Clear 6 r (HexCurve.sample P (route i) t)
  ordered : ∀ E, Isolated E → Synced E (F E)

namespace HexSamples
variable (A : HexSamples P r F) (Y : Mesh P)

def weights (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (F E)) (i : Fin 48) (t : ℝ) : ℝ :=
  if h : Isolated E then
    Y.baseWeight r ((A.ordered E h).read (HexCurve.sample P (A.route i) t)) w
  else 0

def mass (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (F E)) (i : Fin 48) : ℝ :=
  ∫ t in Icc 0 (baseLength (trials j)), A.weights Y E w i t

variable {Y} {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (F E)} {i : Fin 48} {t : ℝ}

lemma weights_nonneg : 0 ≤ A.weights Y E w i t := by
  unfold weights
  split
  · exact (Y.baseWeight_range _ _ _).1
  exact le_rfl

lemma weights_continuous (hP : P.t < 1) : Continuous (A.weights Y E w i) := by
  change Continuous (fun t => A.weights Y E w i t)
  by_cases h : Isolated E
  · simp only [weights,dif_pos h]
    exact (Y.baseWeight_smooth r w).continuous.comp
      ((A.ordered E h).read_continuous.comp (HexCurve.sampled P (A.physical i).chain hP).1)
  simp only [weights,dif_neg h]
  exact continuous_const

theorem coverage (hP : P.t < 1) (hε : 4 * Y.ε ≤ r) :
    ∃ b : CornerCutoff 6 r, (∀ x ∈ R.pts, Y.exteriorField r x = ↑(b.far x)) ∧
      ∀ i, ∀ E, Isolated E → ∀ t ∈ Icc 0 (baseLength (trials j)),
        ∑ w : Y.SlotWord (F E), A.weights Y E w i t =
          b.exterior E (HexCurve.sample P (A.route i) t) := by
  obtain ⟨b,hb,he⟩ := Y.masks_cover hε
  refine ⟨b,hb,?_⟩
  intro i E h t ht
  simp only [weights,dif_pos h]
  rw [(A.ordered E h).word_sum]
  exact he E _ ((HexCurve.sampled P (A.physical i).chain hP).2.1 t ht)

theorem multiplicity (hP : P.t < 1) (hε : 4 * Y.ε ≤ r) (i : Fin 48) :
    ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
      ∑ w : Y.SlotWord (F E), A.mass Y E w i = baseLength (trials j) := by
  obtain ⟨b,_,he⟩ := A.coverage hP hε
  have hh := HexCurve.sampled P (A.physical i).chain hP
  refine b.signed_mass (A.physical i).chain.pos hh.1.continuousOn
    ((ae_restrict_mem measurableSet_Icc).mono (A.clear i)) _ ?_
  intro E h
  unfold mass
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (he i E h))
  exact fun w _ => (A.weights_continuous (w:=w) hP).continuousOn.integrableOn_Icc

end HexSamples
end
end Polygon.Transfer.NormalForm.Sectors

