import Polygon.OrbitWordParamConeCoordinates

/-! # Continuity at the reference cut, with the exact prescribed arrival times -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors
namespace Slab
variable {n m : ℕ} [NeZero n] (D : Circuit n (m+1)) {s : Arms m}

def core (s : Arms m) (i : Fin (m+1)) (e : Bool) : Rays :=
  (flipAngle e (angles D i e),(lengths D 0 (i-1)-s (i-1),s i))

lemma core_radii (hs : D.Cuts s) (i : Fin (m+1)) :
    ‖source D 0 (atSite D (0,s)) i‖ = lengths D 0 (i-1)-s (i-1) ∧
    ‖target D 0 (atSite D (0,s)) i‖ = s i := by
  have hq : atSite D (0,s) = sites D 0 s 0 := by
    change sites D 0 (shiftCut D 0 s) 0 = _
    rw [shiftCut_zero]
  rw [hq,source_eq,target_eq,
    reverseOffset_norm (l:=D.legs (i-1)) (x:=0) (D.length_pos _),
    norm_sampleOffset (v:=departRay (D.legs i) 0) (D.length_pos i)]
  have hi : 0 < (D.legs (i-1)).length 0-s (i-1) := sub_pos.mpr (hs _).2
  simp only [heights_zero,cuts_zero,Pi.zero_apply,radiusAt,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero,sqrt_sq hi.le,sqrt_sq (hs i).1.le]
  exact ⟨rfl,trivial⟩

lemma coordinates_cont (hn : 5 ≤ n) (hs : D.Cuts s) (i : Fin (m+1)) (e : Bool) :
    Tendsto (fun w : Vars n m => coordinates D w.1.1 (atSite D w) i e)
      (𝓝 (0,s)) (𝓝 (core D s i e)) := by
  have h₃ : 3 ≤ n := by omega
  let w₀ : Vars n m := (0,s)
  let z := fun w : Vars n m => w.1.1
  have hz : ContinuousAt z w₀ := by unfold z;fun_prop
  let j := (D.legs i).start
  have hu : ContinuousAt (fun w => movedSide j (z w)) w₀ := by
    have hh : ContDiffAt ℝ 2 (movedSide j) 0 :=
      (point_smooth (j+1)).sub (point_smooth j)
    exact hh.continuousAt.comp_of_eq hz rfl
  have hne : movedSide j (z w₀) ≠ 0 := by
    change movedSide j 0 ≠ 0
    rw [←norm_ne_zero_iff,movedSide_zero,side_unit h₃]
    exact one_ne_zero
  have hp : ContinuousAt (fun w => point j (z w)) w₀ :=
    (point_smooth j).continuousAt.comp_of_eq hz rfl
  let f := fun w => source D (z w) (atSite D w) i
  let g := fun w => target D (z w) (atSite D w) i
  have hf : ContinuousAt f w₀ := (backward_cont h₃ D s i).sub hp
  have hg : ContinuousAt g w₀ := (atSite_cont h₃ D s i).sub hp
  obtain ⟨h₁,h₂⟩ := core_radii D hs i
  have hf' : f w₀ ≠ 0 := norm_pos_iff.mp (h₁.symm ▸ sub_pos.mpr (hs (i-1)).2)
  have hg' : g w₀ ≠ 0 := norm_pos_iff.mp (h₂.symm ▸ (hs i).1)
  have hα := (InnerProductGeometry.continuousAt_angle
    (x:=(movedSide j (z w₀),f w₀)) hne hf').comp (f:=fun w => (movedSide j (z w),f w)) (hu.prodMk hf)
  have hβ := (InnerProductGeometry.continuousAt_angle
    (x:=(movedSide j (z w₀),g w₀)) hne hg').comp (f:=fun w => (movedSide j (z w),g w)) (hu.prodMk hg)
  have ho : ContinuousAt (fun w => opening j (z w)) w₀ := by
    have hh := (continuousAt_pi.mp (continuousAt_pi.mp
      (marked_smooth hn D).continuousAt i) e).fst
    exact hh.comp_of_eq hz rfl
  have hd : ContinuousAt (fun w => directions D (z w) (atSite D w) i e) w₀ := by
    cases e
    · exact ho.prodMk (hα.sub hβ)
    exact ho.prodMk (hα.add hβ)
  have hc : ContinuousAt (fun w => coordinates D (z w) (atSite D w) i e) w₀ :=
    ((flip_cont e).continuousAt.comp hd).prodMk (hf.norm.prodMk hg.norm)
  have he : coordinates D (z w₀) (atSite D w₀) i e = core D s i e :=
    Prod.ext (reference_angles D hn hs i e) (Prod.ext h₁ h₂)
  exact he ▸ hc.tendsto

end Slab


end Polygon.Transfer.NormalForm.Cone
