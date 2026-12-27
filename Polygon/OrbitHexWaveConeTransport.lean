import Polygon.OrbitHexWaveConePrincipal
import Polygon.OrbitHexWavePropagation

/-! For moving windows, the undeformed symbol is fixed by the cone jump.
Compact parameter dependence and a single derivative at the center
suffice for the uniform estimate required by stationary phase. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology MeasureTheory Transfer OrbitMark Quadratic
open scoped SchwartzMap

variable {D : Circuit 6 3} {C : Cutoff} {L h p M : ℝ} {y : space 6}
    {s T : Arms} {z : ℂ}

theorem transport_sum (H : Quadratic.Chart (lengths D 0) T s p) (hs : D.Cuts s) (hp : 0 < p)
    {a : V → ℂ} (ha : a 0 = ↑(∑ η, product D s η 0)) :
    transport H.g H.U a 0 = ↑(∑ η, D.principal s η p) := by
  rw [H.inverse.transport_zero H.origin,ha]
  have hj := morse_det hs hp
  change (fderiv ℝ (transform (scales (lengths D 0) s p)) 0).det = _ at hj
  rw [hj,abs_of_nonneg (Real.sqrt_nonneg _),Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  rw [← principal D (by decide) hs η p,div_eq_inv_mul]

structure Symbols (Θ : Type) [TopologicalSpace Θ] where
  δ : ℝ
  pos : 0 < δ
  symbol : Θ → ℝ → 𝓢(Quadratic.E, ℂ)
  smooth : ContinuousOn (Function.uncurry symbol) (Set.univ ×ˢ Set.Icc 0 δ)
  diff : ∀ θ, ∀ t ∈ Set.Icc 0 δ, DifferentiableAt ℝ (fun u => symbol θ u 0) t
  regular : ContinuousOn (fun a : Θ × ℝ => deriv (fun u => symbol a.1 u 0) a.2)
    (Set.univ ×ˢ Set.Icc 0 δ)

variable {Θ : Type} [TopologicalSpace Θ] (A : Symbols Θ)

def Symbols.pool := Function.uncurry A.symbol '' (Set.univ ×ˢ Set.Icc 0 A.δ)

theorem Symbols.compact [CompactSpace Θ] : IsCompact A.pool :=
  (isCompact_univ.prod isCompact_Icc).image_of_continuousOn A.smooth

theorem Symbols.uniform [CompactSpace Θ] :
    ∃ B : ℝ, ∀ θ, ∀ t ∈ Set.Icc 0 A.δ, t ≤ 1 →
      ‖A.symbol θ t 0 - A.symbol θ 0 0‖ ≤ B * √t := by
  obtain ⟨B,hB⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn A.regular
  refine ⟨|B|, fun θ t ht hu => ?_⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 A.δ := ⟨le_rfl,A.pos.le⟩
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le (A.diff θ)
    (fun u hu => hB (θ,u) ⟨Set.mem_univ _,hu⟩) (convex_Icc _ _) h0 ht
  rw [sub_zero,norm_of_nonneg ht.1] at hd
  exact hd.trans (mul_le_mul (le_abs_self _)
    (by nlinarith [sq_sqrt ht.1,sqrt_nonneg t]) ht.1 (abs_nonneg _))

structure Moving (D : Circuit 6 3) (C : Cutoff) (L h p : ℝ) (y : space 6) (z : ℂ) where
  θ : Θ
  T : Arms
  elapsed : ∑ i, T i = L
  ppos : 0 < p
  s₀ : Arms
  cuts : D.Cuts s₀
  staticChart : Quadratic.Chart (lengths D 0) T s₀ p
  a₀ : V → ℂ
  jump : a₀ 0 = ↑(∑ η, product D s₀ η 0)
  initial : pull (A.symbol θ 0) = transport staticChart.g staticChart.U a₀
  s : Arms
  chart : Quadratic.Chart (lengths D (h • y)) T s p
  a : V → ℂ
  change : pull (A.symbol θ h) = transport chart.g chart.U a
  integral : z = C.chi 3 p • chart.integral a h

variable {A}

theorem Moving.window (W : Moving A D C L h p y z)
    (hh : h ∈ Set.Icc 0 A.δ) (hu : h ≤ 1)
    (hb : ∀ θ, ∀ t ∈ Set.Icc 0 A.δ, t ≤ 1 →
      ‖A.symbol θ t 0 - A.symbol θ 0 0‖ ≤ M * √t) :
    Nonempty (Window D C L h p y A.pool M z) := by
  refine ⟨⟨W.T,W.elapsed,W.s,W.chart,W.a,A.symbol W.θ h,W.change,
    ⟨(W.θ,h),⟨Set.mem_univ _,hh⟩,rfl⟩,⟨W.s₀,W.cuts,?_⟩,W.integral⟩⟩
  rw [← W.change,← transport_sum W.staticChart W.cuts W.ppos W.jump,← W.initial]
  exact hb W.θ h hh hu


def Parametrix (D : Circuit 6 3) (C : Cutoff) (L : ℝ) (x : space 6)
    (F : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ (Θ : Type) (_ : TopologicalSpace Θ) (_ : CompactSpace Θ) (A : Symbols Θ),
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, Admissible L (F h s) ∧
      ∀ t ∈ Set.Icc 0 L, ∀ p,
        (C.band.weight p = 0 ∧ F h s t p = 0) ∨
        Nonempty (Moving A D C L h p (s • x) (F h s t p))

theorem Parametrix.strict {F : ℝ → ℝ → ℝ → ℝ → ℂ}
    (H : Parametrix D C L y F) : StrictWindow D C L y F := by
  obtain ⟨Θ,_,_,A,hA⟩ := H
  obtain ⟨M,hM⟩ := A.uniform
  refine ⟨A.pool,M,A.compact,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin,
    (eventually_lt_nhds A.pos).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h ha hh hd hu s hs
  change 0 < h at hh
  refine ⟨(ha s hs).1,fun t ht p => ?_⟩
  exact ((ha s hs).2 t ht p).imp_right fun W =>
    W.some.window ⟨hh.le,hd.le⟩ hu.le hM

end Polygon.Hexagon.Packet.Front
