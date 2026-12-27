import Polygon.BridgeEdgeFrame

/-! # Uniform local straightness over compact subintervals of a side -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Contact Tangential OrbitMark
open Set Filter Topology Metric Real Strict.Helm
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {R : Body} {K : ℕ → Body} {a b : ℝ}

def Flat (D : Body) (c v : Plane) (a b ρ : ℝ) : Prop :=
  ∀ x ∈ Icc a b, Wall D (frame c v (x,0)) v ρ

private lemma slack (hn : 3 ≤ n) (hR : Regular n R) (F : Frames n R K)
    (i : Fin n) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ᶠ k in atTop, ∀ j : Fin n, j ≠ i →
      ⟪F.v j k,frame (F.c i k) (F.v i k) (a,0)⟫ + ρ < ⟪F.v j k,F.c j k⟫ := by
  simp_rw [eventually_all]
  intro j hj
  have ht := (F.normal j).inner (𝕜:=ℝ)
    (frame_tendsto F i (tendsto_const_nhds (x:=a)) (tendsto_const_nhds (x:=(0:ℝ))))
  rw [frame_foot hn hR i (Ioo_subset_Icc_self ha)] at ht
  have hs := (F.normal j).inner (𝕜:=ℝ) (F.center j)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,normal_unit,one_pow,mul_one] at hs
  have hl := foot_strict hn i ha j hj
  rw [dot_eval] at hl
  filter_upwards [gt_mem_nhds (sub_pos.mpr hl)] with ρ hρ
  have hh := (ht.add_const ρ).eventually_lt hs (by linarith)
  exact hh

lemma flat_eventually (hn : 3 ≤ n) (hR : Regular n R) (F : Frames n R K)
    (he : ∀ᶠ k in atTop, (placed R (Q hn hR ∘ K) K k).pts =
      region (fun i => F.v i k) (fun i => ⟪F.v i k,F.c i k⟫))
    (i : Fin n) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ ρ > 0, ∀ᶠ k in atTop, Flat (placed R (Q hn hR ∘ K) K k)
      (F.c i k) (F.v i k) a b ρ := by
  obtain ⟨ρ,hρ,h₁,h₂⟩ := ((show ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ from self_mem_nhdsWithin).and
    (((slack hn hR F i (a:=a) ⟨ha,hab.trans hb⟩).and
      (slack hn hR F i (a:=b) ⟨ha.trans hab,hb⟩)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [he,h₁,h₂,eventually_all.mpr (F.support)] with k hk h₁' h₂' h₃ x hx
  have hu := (h₃ i).2.1
  refine ⟨hu,?_,?_⟩
  · intro p hp
    rw [hk] at hp
    rw [frame_dot hu,sub_zero]
    exact hp i
  intro p hp hle
  rw [hk]
  intro j
  rw [dot_eval]
  by_cases hi : j = i
  · subst j
    rwa [frame_dot hu,sub_zero] at hle
  have hcv : Convex ℝ {t : ℝ | ⟪F.v j k,frame (F.c i k) (F.v i k) (t,0)⟫ + ρ <
      ⟪F.v j k,F.c j k⟫} := by
    intro u hu' v hv' r s hr hs he'
    have h := frame_combo (F.c i k) (F.v i k) (u,0) (v,0) he'
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero] at h
    simp only [mem_setOf_eq] at hu' hv' ⊢
    rw [h,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    rcases hr.eq_or_lt with hr'|hr'
    · subst r; simp at he'; simpa [he'] using hv'
    nlinarith [mul_lt_mul_of_pos_left hu' hr',mul_le_mul_of_nonneg_left hv'.le hs,
      congrArg (· * ρ) he',congrArg (· * ⟪F.v j k,F.c j k⟫) he']
  have hseg := hcv.segment_subset (x:=a) (y:=b) (h₁' j hi) (h₂' j hi)
  rw [segment_eq_Icc hab.le] at hseg
  have hh : ⟪F.v j k,frame (F.c i k) (F.v i k) (x,0)⟫ + ρ < ⟪F.v j k,F.c j k⟫ := hseg hx
  have ht := support_dist (h₃ j).2.1 p (frame (F.c i k) (F.v i k) (x,0))
  rw [dist_comm] at ht
  linarith [mem_ball.mp hp]

end SideKernel.Edge
end Polygon
