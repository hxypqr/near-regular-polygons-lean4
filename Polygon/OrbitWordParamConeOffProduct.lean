import Polygon.OrbitWordParamConeOffSheets
import Polygon.OrbitWordParamConeUniversal

/-! # A single separated pulse eliminates a whole product of physical windows -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
variable (W : Slab)

def normalized (δ : ℝ) (x y : Plane) (h p T : ℝ) : ℂ :=
  (↑(2*π*h):ℂ)⁻¹ * (W.test h p T).weakKernel δ x y

lemma companion {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ ∈ Ioo (0:ℝ) π, a ≤ π-δ → ∀ (x y : Plane) (h p T : ℝ),
      0 < h → h ≤ 1 → |p| ≤ b → ‖W.normalized δ x y h p T‖ ≤ M/(h^2) := by
  obtain ⟨B,hB,he⟩ := W.universal ha
  refine ⟨(2*π)⁻¹*(B*(1+b)),by positivity,fun δ hd hδ x y h p T hh hu hp => ?_⟩
  rw [normalized,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (he _ hd hδ x y h p T)
    (by positivity : 0 ≤ (2*π*h)⁻¹)).trans ?_
  rw [abs_div,abs_of_pos hh]
  have ht : 1 + |p| / h ≤ (1+b) / h := by
    field_simp
    exact add_le_add hu hp
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hB)
    (by positivity : 0 ≤ (2*π*h)⁻¹)).trans_eq ?_
  field_simp

variable {W}
lemma Rapid.normalized {U : Bool → Set Rays} (H : W.Rapid U)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioo (0:ℝ) π, ∀ x y : Plane,
      (∀ e, physicalRays δ x y e ∈ U e) → ∀ h p T : ℝ, 0 < h → ε ≤ |p| →
      ‖W.normalized δ x y h p T‖ ≤ C*h^j := by
  obtain ⟨B,hB,he⟩ := H (j+1)
  refine ⟨B/(2*π*ε^(j+1)),by positivity,fun δ hd x y hU h p T hh hp => ?_⟩
  have hm := he δ hd x y hU h p T
  rw [abs_div,abs_of_pos hh] at hm
  have hu := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hp hh.le) (j+1))
      (norm_nonneg _)).trans hm
  rw [Slab.normalized,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
  rw [pow_succ h] at hu
  field_simp
  linarith only [hu]

theorem Rapid.product {ι : Type} [Fintype ι] {U : Bool → Set Rays}
    (A : ι → Slab) (i : ι) (H : (A i).Rapid U)
    {ε : ℝ} (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d f T : ι → ℝ) (x y : ι → Plane),
      (∀ k, d k ∈ Ioo (0:ℝ) π ∧ a ≤ π-d k ∧ |f k| ≤ b) → ε ≤ |f i| →
      (∀ e, physicalRays (d i) (x i) (y i) e ∈ U e) →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        ‖∏ k, (A k).normalized (d k) (x k) (y k) h (f k) (T k)‖ ≤ C*h^j := by
  classical
  let S := Finset.univ.erase i
  choose M hm he using fun k => (A k).companion ha hb
  obtain ⟨C,hC,hc⟩ := H.normalized hε (j+2*S.card)
  have hp : 0 ≤ ∏ k ∈ S, M k := Finset.prod_nonneg fun k _ => hm k
  refine ⟨C * ∏ k ∈ S, M k,by positivity,fun d f T x y hd hf hU h hh hu => ?_⟩
  let g := fun k => (A k).normalized (d k) (x k) (y k) h (f k) (T k)
  have hi := hc _ (hd i).1 _ _ hU h _ (T i) hh hf
  have hk (k) : ‖g k‖ ≤ M k / h^2 :=
    he k _ (hd k).1 (hd k).2.1 _ _ h _ _ hh hu (hd k).2.2
  change ‖∏ k, g k‖ ≤ _
  rw [←Finset.mul_prod_erase _ g (Finset.mem_univ i),norm_mul,norm_prod]
  refine (mul_le_mul hi (Finset.prod_le_prod (fun k _ => norm_nonneg (g k))
    (fun k _ => hk k)) (by positivity) (by positivity)).trans_eq ?_
  change C*h^(j+2*S.card) * (∏ k ∈ S, M k / h^2) = _
  rw [Finset.prod_div_distrib,Finset.prod_const,pow_add,pow_mul]
  field_simp

end Slab


end Polygon.Transfer.NormalForm.Cone
