import Polygon.OrbitWordParamConeTail

/-! # Uniform principal jump and the normalized residual on compact radial windows -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} {ψ a b ε : ℝ}

def box (a b : ℝ) := Set.Icc a b ×ˢ Set.Icc a b

lemma box_compact (a b : ℝ) : IsCompact (box a b) := isCompact_Icc.prod isCompact_Icc

theorem uniform_front (hn : 5 ≤ n) (ha : 0 < a)
    (hs : cos (π^2 / wedge n) ≠ cos (π*ψ / wedge n)) :
    ∃ d : ℝ, 0 < d ∧ ∃ F : (ℝ × ℝ) → ℝ → ℂ, ∀ u ∈ box a b, ∀ t ∈ Set.Icc 0 d,
      AnalyticAt ℝ (F u) t ∧ F u t = ↑(after n ψ u.1 u.2 t) ∧
        ContDiffAt ℝ ∞ (Function.uncurry F) (u,t) := by
  obtain ⟨φ,hφ,he⟩ := angular_average (wedge n/π) hs
  let g (w : ℝ × (ℝ × ℝ)) := offset w.2.1 w.2.2 w.1
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ box a b, AnalyticAt ℝ φ (g (t,u)) ∧
      (0 ≤ g (t,u) → φ (g (t,u)) =
        Front.integral (π^2/wedge n) (π*ψ/wedge n) (wedge n/π) (g (t,u))) := by
    apply (box_compact a b).eventually_forall_of_forall_eventually
    intro u h
    have hr := ha.trans_le h.1.1
    have ht := ha.trans_le h.2.1
    have hg : ContinuousAt g (0,u) := by
      unfold g offset
      apply ContinuousAt.div <;> first | fun_prop | dsimp; positivity
    have hz : g (0,u) = 0 := by simp [g,offset]
    have hg' : Tendsto g (𝓝 (0,u)) (𝓝 0) := by simpa only [hz] using hg.tendsto
    exact hg'.eventually (hφ.eventually_analyticAt.and he)
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp hu
  let A (u : ℝ × ℝ) (t : ℝ) :=
    -φ (offset u.1 u.2 t) / (4*π^2*(wedge n/π)*√(2*u.1*u.2))
  refine ⟨d/2,half_pos hd,fun u => Complex.ofRealCLM ∘ A u,fun u hu t ht => ?_⟩
  have hr := ha.trans_le hu.1.1
  have hs' := ha.trans_le hu.2.1
  have hπ := wedge_pos hn
  have h₀ := ht.1
  have h₁ : t ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg h₀]
    exact ht.2.trans_lt (half_lt_self hd)
  obtain ⟨hf,hf'⟩ := hD h₁ u hu
  have hf₀ : AnalyticAt ℝ φ (offset u.1 u.2 t) := hf
  have ho : 0 ≤ offset u.1 u.2 t := by
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right h₀) _)
  refine ⟨?_,?_,?_⟩
  · have ht' : AnalyticAt ℝ (offset u.1 u.2) t :=
      (((analyticAt_const.add analyticAt_id).pow 2).sub analyticAt_const).div_const
    have hA : AnalyticAt ℝ (A u) t := (hf₀.comp (f:=offset u.1 u.2) ht').neg.div_const
    exact (Complex.ofRealCLM.analyticAt _).comp (f:=A u) hA
  · change (↑(-φ (g (t,u)) / _):ℂ) = _
    rw [hf' ho]
    rfl
  · let G := fun z : (ℝ × ℝ) × ℝ => offset z.1.1 z.1.2 z.2
    have hG : ContDiffAt ℝ ∞ G (u,t) := by
      unfold G offset
      apply ContDiffAt.div <;> first | fun_prop | dsimp; positivity
    have hA : ContDiffAt ℝ ∞ (Function.uncurry A) (u,t) := by
      refine (hf₀.contDiffAt.comp (f:=G) (u,t) hG).neg.div ?_ ?_
      · apply ContDiffAt.mul contDiffAt_const
        apply ContDiffAt.sqrt <;> first | fun_prop | dsimp; positivity
      · dsimp
        positivity
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp (f:=Function.uncurry A) (u,t) hA

end Cone

end Polygon.Transfer.NormalForm
