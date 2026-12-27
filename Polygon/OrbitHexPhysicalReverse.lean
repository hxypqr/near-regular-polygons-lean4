import Polygon.OrbitHexPhysicalDistance

/-! Time reversal on the actual three-leg words. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer Finset

def rev (p : Leg 6) : Leg 6 where
  start := p.finish
  finish := p.start
  word := p.word.reverse
  nonzero := by
    have h : 0 < arm p.start p.finish p.word 0 := norm_pos_iff.mpr (sub_ne_zero.mpr p.nonzero)
    rw [arm_reverse] at h
    exact sub_ne_zero.mp (norm_pos_iff.mp h)

lemma rev_length (p : Leg 6) : (rev p).length = p.length :=
  (arm_reverse p.start p.finish p.word).symm

lemma rev_out (p : Leg 6) : outgoing (rev p) = incoming p := rfl

lemma rev_in (p : Leg 6) : incoming (rev p) = outgoing p := by
  simp only [incoming,rev,List.reverse_reverse,outgoing]

def revLegs (w : Fin 3 → Leg 6) (i : Fin 3) := rev (w (-i-1))

lemma rev_alpha (D : Circuit 6 3) (i : Fin 3) :
    alpha (revLegs D.legs) i = betaRay D.legs (-i) := by
  rw [alpha,betaRay,revLegs,revLegs,rev_in,show -(i-1)-1 = -i by abel]
  change InnerProductGeometry.angle (side (D.legs (-i-1)).finish) _ = _
  rw [D.joins]

lemma rev_beta (D : Circuit 6 3) (i : Fin 3) :
    betaRay (revLegs D.legs) i = alpha D.legs (-i) := by
  rw [alpha,betaRay,revLegs,rev_out]
  change InnerProductGeometry.angle (side (D.legs (-i-1)).finish) _ = _
  rw [D.joins]

lemma flip_strict {x y : ℝ} (h : StrictJoint 6 x y) : StrictJoint 6 y x := by
  refine ⟨h.right,h.left,?_,?_⟩
  · rw [← neg_sub x y,mul_neg,neg_div,cos_neg]
    exact h.same
  · rw [add_comm y x]
    exact h.opposite

lemma flip_density (x y : ℝ) : diffraction 6 y x = diffraction 6 x y := by
  rw [diffraction,diffraction,add_comm y x,← neg_sub x y,cone,cone,mul_neg,neg_div,cos_neg]
  rfl

def backwards (D : Circuit 6 3) : Circuit 6 3 where
  legs := revLegs D.legs
  joins i := by
    change (D.legs (-(i-1)-1)).start = (D.legs (-i-1)).finish
    rw [show -(i-1)-1 = -i by abel,D.joins]
  strict i := by rw [rev_alpha,rev_beta]; exact flip_strict (D.strict _)

lemma backwards_length (D : Circuit 6 3) :
    totalLength (backwards D).legs = totalLength D.legs := by
  funext x
  have he : Function.Bijective (fun i : Fin 3 => -i-1) := by
    exact Function.Involutive.bijective (fun i => by simp)
  simp only [totalLength,backwards,revLegs,rev_length]
  exact Equiv.sum_comp (Equiv.ofBijective _ he) (fun i => (D.legs i).length x)

lemma backwards_weight (D : Circuit 6 3) : (backwards D).W = D.W := by
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun i : Fin 3 => -i-1)
    (Function.Involutive.bijective (fun i => by simp))
  have hh : (backwards D).hits = D.hits := by
    simp only [Circuit.hits,backwards,revLegs,rev,List.length_reverse]
    exact Equiv.sum_comp e (fun i => (D.legs i).word.length)
  have hn : (∏ i, diffraction 6 (alpha (backwards D).legs i) (betaRay (backwards D).legs i)) =
      ∏ i, diffraction 6 (alpha D.legs i) (betaRay D.legs i) := by
    simp only [backwards,rev_alpha,rev_beta]
    rw [← Equiv.prod_comp (Equiv.neg (Fin 3))
      (fun i => diffraction 6 (alpha D.legs i) (betaRay D.legs i))]
    exact prod_congr rfl fun _ _ => flip_density _ _
  have hd : (∏ i, √(((backwards D).legs i).length 0)) = ∏ i, √((D.legs i).length 0) := by
    simp only [backwards,revLegs,rev_length]
    exact Equiv.prod_comp e (fun i => √((D.legs i).length 0))
  rw [Circuit.W,Circuit.W,hh,prod_div_distrib,prod_div_distrib,hn,hd]

end Polygon.Hexagon.Physical

