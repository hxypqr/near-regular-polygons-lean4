import Polygon.BridgeHalf
import Polygon.BridgeJoint
import Polygon.FromCapacity

/-! The conditional bridge formula at positive height gives the exact
one-sided limit. The proof derives the half-plane majorant at the
reciprocal eigenvalue and uses the actual variational heat series. -/
noncomputable section
namespace Polygon.SideKernel
open Filter Topology Real Set Clusters Hinge.Tent Chord MeasureTheory

variable {Ω E V : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {R : Body}
  {D : Excursion μ (Chord.slope n) E} (P : Joint D V)

def Identity (R : Body) (U : ℕ → ℝ → ℝ) (s r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → HasSum (fun j => exp (-t*eigen R j)*(U j r)^2)
    (flat t r * P.survival t s (r/√(2*t)))

variable {P} {U : ℕ → ℝ → ℝ} {s r : ℝ}

theorem Identity.majorant (h : Identity P R U s r) : HalfBound R U r := by
  intro t ht
  refine ⟨(h t ht).summable,?_⟩
  rw [(h t ht).tsum_eq]
  have hx : 0 ≤ flat t r := div_nonneg
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (by positivity)
  exact mul_le_of_le_one_right hx (measureReal_le_one)

theorem survive {q t : ℝ} (ht : 0 < t) (g : ℕ → ℝ)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Identity P R U s r)
    (hu : ∀ j, Tendsto (fun r => (U j r / r)^2) (𝓝[>] (0:ℝ)) (𝓝 (q*(g j)^2))) :
    Tendsto (P.survival t s) (𝓝[>] (0:ℝ))
      (𝓝 (q * ∑' j, 4*π*t^2*exp (-t*eigen R j)*(g j)^2)) := by
  have hb := normal_limit ht g (h.mono fun _ hh => hh.majorant) hu
  have hl := hb.div (flat_limit ht) one_ne_zero
  rw [div_one] at hl
  have hc : Tendsto (fun ε : ℝ => ε*√(2*t)) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hd : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hd.mul_const (√(2*t))
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_pos hε (by positivity)
  refine (hl.comp hc).congr' ?_
  filter_upwards [hc.eventually h,hc.eventually ((flat_limit ht).eventually_ne one_ne_zero)]
    with ε hε he
  rw [Function.comp_apply,Pi.div_apply,diagonal,(hε t ht).tsum_eq,mul_div_cancel_right₀ _
    (by positivity : √(2*t) ≠ 0),← mul_assoc,mul_div_cancel_left₀ _ he]

variable {g : ℕ → Boundary R → ℝ} {f : Boundary R → ℝ} {q : ℝ → ℝ}

/-- Diagonal transition density at positive height and the individual
normal traces on the open side. -/
def Values (P : Joint D V) (F : Folding R g f) (q : ℝ → ℝ) :=
  ∀ s : ℝ, 0 < s → s < 1 → ∃ U : ℕ → ℝ → ℝ,
    (∀ᶠ r in 𝓝[>] (0:ℝ), Identity P R U s r) ∧
    ∀ j, Tendsto (fun r => (U j r/r)^2) (𝓝[>] (0:ℝ)) (𝓝 (q s*(g j (F.γ s))^2))

theorem Values.bridge [FiniteDimensional ℝ V] {F : Folding R g f}
    (data : Values P F q) (hn : 3 ≤ n) (hR : Regular n R)
    (hq : Hinge.Weight q) (hc : ∀ j, Continuous (g j)) (hg : Growth (eigen R) g)
    {b₀ b₁ ν η : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hν : 1 < ν) (hη : 0 < η)
    (hj : ∀ᶠ t in 𝓝[>] (0:ℝ), Hinge.Corner F.profile b₀ b₁ ν η t) :
    Hinge.Bridge μ D.X q F.profile := by
  apply P.bridge hn hR hq hb₀ hb₁ hν hη
  filter_upwards [hj,self_mem_nhdsWithin] with t hjt (ht : 0 < t)
  refine ⟨hjt,hq.cont.mul ((F.side hg hc).2 t ht).1,?_⟩
  intro a ha ha'
  obtain ⟨U,hU,hu⟩ := data a ha ha'
  exact survive ht (fun j => g j (F.γ a)) hU hu

end Polygon.SideKernel
