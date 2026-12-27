import Polygon.OrbitTransfer

/-! # The squared half-gap of an isolated marked double eigenvalue

The projected second cluster moment follows from heat-tail separation.
The square of the centered mean contributes zero to the quotient by
products. No analytic orderings of the eigenvalue branches are used. -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Finset Module Tail OrbitMark OrbitFactor

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {ι : Type} [Fintype ι]

def Doublet (R : Body) (i : ℕ) : Prop :=
  ∀ j, eigen R j = eigen R i ↔ j = i ∨ j = i+1

def centre (hn : 3 ≤ n) (hR : Regular n R) (i : ℕ) (x : space n) :=
  (roots hn hR i x + roots hn hR (i+1) x) / 2 - eigen R i

def splitting (hn : 3 ≤ n) (hR : Regular n R) (i : ℕ) (x : space n) :=
  ((roots hn hR (i+1) x - roots hn hR i x) / 2)^2

theorem roots_origin (hn : 3 ≤ n) (hR : Regular n R) (j : ℕ) :
    roots hn hR j 0 = eigen R j := by
  have h := (motion hn hR (j+1) j (Nat.lt_succ_self _) 0).trans_tendsto
    (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  simp only [smul_zero] at h
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)

theorem moment_mem (Z : Contours hn hR J) (S : MarkedSeries hn hR)
    (A : Invariants n ι) (i : ℕ) (hi : Doublet R i) :
    A.presentationMap.project
      (pieces n (roots hn hR) (eigen R) i 2 + pieces n (roots hn hR) (eigen R) (i+1) 2)
        ∈ Submodule.span ℝ (S.fullRow A '' Set.Ioi 0) := by
  by_contra he
  obtain ⟨L,hL,hk⟩ := Submodule.exists_le_ker_of_notMem he
  let M := L.comp A.presentationMap.project
  have hm (t) (hp : 0 < t) : M (Wave.jet n (full hn hR t)) = 0 := by
    unfold M
    rw [LinearMap.comp_apply,heat_row Z S A hp]
    exact hk (Submodule.subset_span ⟨t,hp,rfl⟩)
  obtain ⟨k,hk'⟩ := ((gapCutoff_cofinal R).eventually (eventually_gt_atTop (i+1))).exists
  change i+1 < gapCutoff R k at hk'
  have heq : (range (gapCutoff R k)).filter (fun j => eigen R j = eigen R i) = {i,i+1} := by
    ext j
    simp only [mem_filter,mem_range,hi j,mem_insert,mem_singleton]
    omega
  have h := clusters Z M hm k _ (mem_image_of_mem _ (mem_range.mpr
    (show i < gapCutoff R k by omega))) 2 (by omega)
  rw [moments,heq,sum_pair (by omega : i ≠ i+1),← map_add] at h
  exact hL h

set_option maxHeartbeats 1200000 in
theorem projected_square (A : Invariants n ι) {f : space n → ℝ}
    (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0)
    (hi : ∀ g x, f (action n g x) = f x) :
    A.presentationMap.project (Wave.jet n (fun x => (f x)^2)) = 0 := by
  obtain ⟨F,hF,he⟩ := factor (V:=↥(space n)) (G:=DihedralGroup n)
    A.generates A.invariant hf (fun g => Eventually.of_forall (hi g))
  have hF₀ : F 0 = 0 := by
    have h := he.self_of_nhds
    rw [coords_zero,h₀] at h
    exact h.symm
  obtain ⟨P,hP⟩ := (show AnalyticAt ℝ (fun x => (f x)^2) 0 from hf.pow 2)
  have h := A.symm.projection.derivative A.symm.generates.1 A.symm.degrees hP
    (show AnalyticAt ℝ (fun x => (F x)^2) 0 from hF.pow 2)
    (he.mono fun _ h => congrArg (fun z : ℝ => z^2) h)
  rw [A.presentationMap_project,jet_eq (E:=↥(space n)) hP n]
  change A.symm.projection.project (jet n P) = 0
  apply h.hasFDerivAt.unique
  simp only [sq]
  change HasFDerivAt (F * F) (0 : (ι → ℝ) →L[ℝ] ℝ) 0
  simpa [hF₀] using (hF.differentiableAt.hasFDerivAt.mul hF.differentiableAt.hasFDerivAt)

set_option maxHeartbeats 1200000 in
theorem splitting_mem (Z : Contours hn hR J) (S : MarkedSeries hn hR)
    (A : Invariants n ι) (i : ℕ) (hi : Doublet R i)
    (hc : AnalyticAt ℝ (centre hn hR i) 0)
    (hs : ContDiffAt ℝ (n:ℕ) (splitting hn hR i) 0) :
    A.presentationMap.project (Wave.jet n (splitting hn hR i)) ∈
      Submodule.span ℝ (S.fullRow A '' Set.Ioi 0) := by
  have he := (hi (i+1)).mpr (Or.inr rfl)
  have h₀ : centre hn hR i 0 = 0 := by
    rw [centre,roots_origin,roots_origin,he]
    ring
  have hinv (g : DihedralGroup n) (x : space n) :
      centre hn hR i (action n g x) = centre hn hR i x := by
    simp only [centre,roots,← eigen_congr (body_congr hn hR x g)]
  let f := fun x => (centre hn hR i x)^2
  have hf : ContDiffAt ℝ (n:ℕ) f 0 := hc.contDiffAt.pow 2
  have hp : A.presentationMap.project (Wave.jet n f) = 0 := projected_square A hc h₀ hinv
  have heq : (1/2:ℝ) • (pieces n (roots hn hR) (eigen R) i 2 +
      pieces n (roots hn hR) (eigen R) (i+1) 2) =
      Wave.jet n (splitting hn hR i) + Wave.jet n f := by
    funext x
    simp only [Pi.smul_apply,Pi.add_apply,pieces,along hs x,along hf x,← map_add,← map_smul]
    apply congrArg (extract n)
    funext t
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Function.comp_apply,Wave.line_apply,
      f,splitting,centre,he]
    ring
  have hm := (Submodule.span ℝ (S.fullRow A '' Set.Ioi 0)).smul_mem
    (1/2:ℝ) (moment_mem Z S A i hi)
  rw [← map_smul,heq,map_add,hp,add_zero] at hm
  exact hm

end Transfer
end Polygon
