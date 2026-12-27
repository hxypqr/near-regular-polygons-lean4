import Polygon.OrbitDegree
import Polygon.OrbitMarkGauge
import Polygon.OrbitMarkDimension
import Polygon.TailFanMap

/-! # The triangular marked slice is the full permutation representation

Send the three arbitrary radial displacements to their centered list. The two
nonparallel reference rays make this map injective. Centering commutes with
every reference symmetry, and the resulting permutations exhaust S₃.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Tri
open OrbitMark Finset Module

def spikes (y : Fin 3 → ℝ) (i : Fin 3) := y i • vertex 3 i

def mark : (Fin 3 → ℝ) →ₗ[ℝ] ↥(space 3) where
  toFun y := ⟨WithLp.toLp 2 (centered (spikes y)),centered_sum (by decide) _,by
    change ∑ i : Fin 3, inner ℝ (J (vertex 3 i)) (centered (spikes y) i) = 0
    simp only [centered,spikes,inner_sub_right,inner_smul_right,J_inner_self,mul_zero,zero_sub,
      sum_neg_distrib,← sum_inner,← map_sum,vertex_sum (by decide : 3 ≤ 3),map_zero,
      inner_zero_left,neg_zero]⟩
  map_add' y z := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change centered (spikes (y+z)) i = centered (spikes y) i + centered (spikes z) i
    simp only [centered,spikes,mean,Pi.add_apply,add_smul,sum_add_distrib,smul_add]
    abel
  map_smul' a y := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change centered (spikes (a • y)) i = a • centered (spikes y) i
    simp only [centered,spikes,mean,Pi.smul_apply,smul_assoc,← smul_sum,smul_sub]
    module

lemma mark_apply (y : Fin 3 → ℝ) (i : Fin 3) :
    (mark y).val i = centered (spikes y) i := rfl

theorem mark_injective : Function.Injective mark := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  have he (i : Fin 3) : y i • vertex 3 i = mean (spikes y) := by
    apply sub_eq_zero.mp
    change (mark y).val i = 0
    rw [hy]
    rfl
  have h01 := (he 0).trans (he 1).symm
  have hp : 0 < vertex 3 0 0 * vertex 3 1 1 - vertex 3 0 1 * vertex 3 1 0 :=
    Tail.Fan.radial_pos (by decide : 3 ≤ 3) 0
  have h0 : y 0 = 0 := by
    have h := congrArg (fun w : Plane => w 0 * vertex 3 1 1 - w 1 * vertex 3 1 0) h01
    simp only [PiLp.smul_apply,smul_eq_mul] at h
    apply (mul_eq_zero.mp (show y 0 * (vertex 3 0 0 * vertex 3 1 1 -
      vertex 3 0 1 * vertex 3 1 0) = 0 by linear_combination h)).resolve_right hp.ne'
  have hm := (he 0).symm
  rw [h0,zero_smul] at hm
  funext i
  exact (smul_eq_zero.mp ((he i).trans hm)).resolve_right
    (norm_pos_iff.mp ((vertex_norm (by decide : 3 ≤ 3) i).symm ▸ radius_pos (by decide)))

def chart : (Fin 3 → ℝ) ≃ₗ[ℝ] ↥(space 3) :=
  LinearEquiv.ofBijective mark ⟨mark_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [dimension (by decide : 3 ≤ 3),finrank_pi,Fintype.card_fin])).mp mark_injective⟩

theorem chart_action (g : DihedralGroup 3) (y : Fin 3 → ℝ) :
    chart (y ∘ (perm g).symm) = action 3 g (chart y) := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  obtain ⟨j,rfl⟩ := (perm g).surjective i
  change (mark _).val (perm g j) = (act g (mark y)).val (perm g j)
  rw [act_apply,mark_apply,mark_apply]
  unfold centered mean
  rw [← Equiv.sum_comp (perm g) (spikes (y ∘ (perm g).symm))]
  simp only [spikes,Function.comp_apply,Equiv.symm_apply_apply,map_sub,map_smul,map_sum,ortho_vertex]

theorem perm_surjective : Function.Surjective (perm (n:=3)) := by
  suffices Function.Bijective (perm (n:=3)) from this.2
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [DihedralGroup.card,Fintype.card_perm,Fintype.card_fin]; decide⟩
  intro g h e
  have h0 := Equiv.congr_fun e 0
  have h1 := Equiv.congr_fun e 1
  have hn : ∀ i j : Fin 3, i = -j → i+1 = -1 + -j → False := by decide
  cases g <;> cases h <;> simp [perm] at h0 h1 ⊢
  · exact (ZMod.finEquiv 3).symm.injective h0
  · exact hn _ _ h0 h1
  · exact hn _ _ h0.symm h1.symm
  · exact (ZMod.finEquiv 3).symm.injective h0

end OrbitFactor.Tri
end Polygon
