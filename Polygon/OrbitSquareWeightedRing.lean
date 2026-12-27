import Polygon.OrbitSquareWeights

noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Filter Topology

variable {f g : Slice → ℝ} {r s : Square.Row}

set_option maxHeartbeats 1000000 in
lemma Expansion.mul (hf : Expansion f r) (hg : Expansion g s) :
    Expansion (f*g) (f 0 • s + g 0 • r) := by
  obtain ⟨a,b,c,hf⟩ := hf
  obtain ⟨a',b',c',hg⟩ := hg
  refine ⟨f 0*a'+g 0*a+r 0*s 0,f 0*b'+g 0*b+r 0*s 1+r 1*s 0,
    f 0*c'+g 0*c+r 1*s 1,fun x => ?_⟩
  obtain ⟨p,hp,ep⟩ := hf x
  obtain ⟨q,hq,eq⟩ := hg x
  let F := high r x + residual a b c x
  let G := high s x + residual a' b' c' x
  refine ⟨fun t => f 0 * q t + g 0 * p t + low r x * (G+t^2*q t) +
    low s x * (F+t^2*p t) + t^2 * (F+t^2*p t) * (G+t^2*q t), by fun_prop,fun t => ?_⟩
  simp only [Pi.mul_apply,ep,eq,low_mix,high_mix,residual_mix,F,G]
  ring

variable {ι : Type} [Fintype ι]

theorem expansion (A : Invariants 4 ι) (hf : f ∈ Algebra.adjoin ℝ (Set.range generators)) :
    ∃ r, Expansion f r ∧ A.projection.project f = rowEquiv A r := by
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨_,generator i,(rowEquiv_single A i).symm⟩
  | algebraMap a =>
    exact ⟨_,constant a,(A.projection.constant a).trans (map_zero (rowEquiv A)).symm⟩
  | add f g _ _ hf hg =>
    obtain ⟨r,hr,er⟩ := hf
    obtain ⟨s,hs,es⟩ := hg
    exact ⟨_,hr.add hs,by rw [map_add,er,es,map_add]⟩
  | mul f g h₁ h₂ hf hg =>
    obtain ⟨r,hr,er⟩ := hf
    obtain ⟨s,hs,es⟩ := hg
    refine ⟨_,hr.mul hs,?_⟩
    rw [Tri.projected_mul A.projection ((adjoin_eq A).symm ▸ h₁) ((adjoin_eq A).symm ▸ h₂),
      er,es,map_add,map_smul,map_smul]

end Polygon.OrbitFactor.Quad.Weighted
