import Polygon.OrbitHexWaveTrace

/-! The fixed order-six derivative bound on a single unnormalised
complex trace gives the loss 13/2 for every real projection. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology OrbitMark Transfer Physical

def Loss6 (T : ℝ → ℝ → ℂ) : Prop :=
  ∀ m : ℕ, ∃ A : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ),
    ContDiffOn ℝ ((m+1 : ℕ) : WithTop ℕ∞) (T h) (Set.Icc 0 1) ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedDerivWithin (m+1) (T h) (Set.Icc 0 1) s‖ ≤ A*h^(-(6:ℝ))

theorem Loss6.project {T : ℝ → ℝ → ℂ} (hT : Loss6 T) (p : ℂ →L[ℝ] ℝ) :
    Wave.Loss (5+(↑(3:ℕ):ℝ)/2)
      (fun h s => h ^ (-(1:ℝ)/2) * p (T h s)) := by
  intro m
  obtain ⟨A,hA⟩ := hT m
  refine ⟨‖p‖*A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h ha hh
  change 0 < h at hh
  let P : ℂ →L[ℝ] ℝ := h ^ (-(1:ℝ)/2) • p
  change ContDiffOn ℝ _ (P ∘ T h) _ ∧ ∀ s ∈ _, ‖iteratedDerivWithin _ (P ∘ T h) _ s‖ ≤ _
  rw [← Nat.cast_succ]
  refine ⟨P.contDiff.comp_contDiffOn ha.1,fun s hs => ?_⟩
  have hw := P.norm_iteratedFDerivWithin_comp_left (ha.1 s hs)
    (uniqueDiffOn_Icc zero_lt_one) hs (le_refl (↑(m+1:ℕ) : WithTop ℕ∞))
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at hw
  refine hw.trans ((mul_le_mul_of_nonneg_left (ha.2 s hs) (norm_nonneg P)).trans ?_)
  rw [show ‖P‖ = h ^ (-(1:ℝ)/2) * ‖p‖ by
        unfold P; rw [norm_smul,Real.norm_of_nonneg (by positivity)],
    show -(5+(↑(3:ℕ):ℝ)/2) = -1/2 + -(6:ℝ) by norm_num,Real.rpow_add hh]
  exact le_of_eq (by ring)

variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C : Cutoff} {b : ℕ} {x : space 6}

theorem derivative (hb : 0 < b) (d : ℕ)
    (h : Loss6 (fun h => raw hn hR C (baseLength b) h ∘ Wave.line x)) :
    Wave.Loss (5+(↑(3:ℕ):ℝ)/2)
      (fun h => (family hb).bandTrace hn hR C d h ∘ Wave.line x) := by
  intro m
  obtain ⟨A,hA⟩ := h.project (projected (baseLength b) d) m
  refine ⟨A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with t ht hp
  have he : (family hb).bandTrace hn hR C d t ∘ Wave.line x =
      fun s => t ^ (-(1:ℝ)/2) * projected (baseLength b) d
        ((raw hn hR C (baseLength b) t ∘ Wave.line x) s) := by
    funext s
    exact to_trace hn hR C _ d hp _
  rw [he]
  exact ht

end Polygon.Hexagon.Packet
