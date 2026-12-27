import Polygon.OrbitGramSquare

/-! # The differential of the full normal map at the zero section -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Gram
open Real Filter Topology
open scoped ContDiff
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {m : ℕ} {d : D}

variable {B : Field (D × Vec m) m} {A : D × Vec m → Vec m → Vec m}

def normal (A : D × Vec m → Vec m → Vec m) (v : D × Vec m) :=
  (v.1,A v v.2)

lemma Square.zero (S : Square B (d,0) A) (t : D × Vec m) : A t 0 = 0 := by
  simpa using S.scale t 0 0

lemma Square.fixed (S : Square B (d,0) A) (t : D) : normal A (t,0) = (t,0) :=
  Prod.ext rfl (S.zero _)

lemma Square.analytic (S : Square B (d,0) A) :
    ContDiffAt ℝ ω (normal A) (d,0) :=
  contDiffAt_fst.prodMk (S.smooth _ contDiffAt_snd)

lemma Square.normal_deriv (S : Square B (d,0) A) (v : D × Vec m) :
    fderiv ℝ (normal A) (d,0) v = (v.1,A (d,0) v.2) := by
  let z : D × Vec m := (d,0)
  let w := fun t : ℝ => z + t • v
  have hw : w 0 = (d,0) := by simp [w,z]
  have hw' : HasDerivAt w v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have he : HasFDerivAt (normal A) (fderiv ℝ (normal A) (d,0)) (w 0) := by
    rw [hw]
    exact (S.analytic.differentiableAt (by simp)).hasFDerivAt
  apply (he.comp_hasDerivAt 0 hw').unique
  let r := fun t : ℝ => (v.1,A (w t) v.2)
  have h : DifferentiableAt ℝ r 0 := by
    have hh : ContDiffAt ℝ ω (fun x => A x v.2) (w 0) := by
      rw [hw]
      exact S.smooth _ contDiffAt_const
    exact (differentiableAt_const _).prodMk ((hh.differentiableAt (by simp)).comp 0 hw'.differentiableAt)
  have heq : normal A ∘ w = fun t => z + t • r t := by
    funext t
    change ((w t).1,A (w t) (0+t • v.2)) = _
    rw [zero_add,S.scale]
    simp [w,r,z]
  rw [heq]
  simpa [r,hw] using ((hasDerivAt_id' (0:ℝ)).smul h.hasDerivAt).const_add z

theorem Square.inj (S : Square B (d,0) A) (H : Positive B (d,0)) :
    Function.Injective (fderiv ℝ (normal A) (d,0)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change fderiv ℝ (normal A) (d,0) v = 0 at hv
  rw [S.normal_deriv] at hv
  have he₁ : v.1 = 0 := congrArg Prod.fst hv
  refine Prod.ext he₁ ?_
  by_contra h
  have he : A (d,0) v.2 = 0 := congrArg Prod.snd hv
  have hp := H.pos v.2 h
  rw [S.form.self_of_nhds,he] at hp
  simp at hp

end Polygon.Transfer.NormalForm.Sectors.Gram

