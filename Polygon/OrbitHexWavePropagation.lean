import Polygon.OrbitHexWaveWindowIntegral

/-! A formulation of the remaining input using actual cyclic integrals
before the normal or the free variables are integrated out. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology MeasureTheory Transfer OrbitMark Quadratic
open scoped SchwartzMap

open Physical

variable {D : Circuit 6 3} {C : Cutoff} {L : ℝ} {x : space 6}
    {j : Fin 12} {U : Routes j} {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}

def StrictWindow (D : Circuit 6 3) (C : Cutoff) (L : ℝ) (x : space 6)
    (F : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ (K : Set 𝓢(Quadratic.E, ℂ)) (M : ℝ), IsCompact K ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, Admissible L (F h s) ∧
      ∀ t ∈ Set.Icc 0 L, ∀ p,
        (C.band.weight p = 0 ∧ F h s t p = 0) ∨
        Nonempty (Window D C L h p (s • x) K M (F h s t p))

theorem StrictWindow.integral {F : ℝ → ℝ → ℝ → ℝ → ℂ}
    (H : StrictWindow D C L x F) (hL : 0 < L) :
    Rate 1 (fun h s => average L (F h s) - main C L D h (s • x)) := by
  obtain ⟨K,M,hK,hF⟩ := H
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (major_continuous.comp continuous_fourierNormal).continuousOn
  have hb : ∀ a ∈ K, major (fourierNormal a) ≤ |B| :=
    fun a ha => ((le_abs_self _).trans (hB _ ha)).trans (le_abs_self _)
  refine ⟨L * (∫ p, |C.chi 3 p|) * (√(2*π) * (|B|+M)),?_⟩
  filter_upwards [hF,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hf hh hu s hs
  change 0 < h at hh
  obtain ⟨ha,he⟩ := hf s hs
  refine (average_error (C:=C) (M:=√(2*π) * (|B|+M) * h) hL hh ha ?_).trans ?_
  · intro t ht p
    rcases he t ht p with ⟨hp,hz⟩ | W
    · simp [hz,leadingDensity,hp,Cutoff.chi,stationaryTerm]
    · exact W.some.bound hh hu.le (abs_nonneg B) hb
  · rw [Real.rpow_one]
    exact le_of_eq (by ring)

structure Propagation (hn : 3 ≤ 6) (hR : Regular 6 R) (U : Routes j) (C : Cutoff)
    (x : space 6) where
  localTrace : Circuit 6 3 → ℝ → ℝ → ℝ → ℝ → ℂ
  split : Rate (3/4) (fun h s => raw hn hR C (baseLength (trials j)) h (s • x) -
    ∑ D ∈ U.pool, average (baseLength (trials j)) (localTrace D h s))
  strict : ∀ D ∈ U.pool, StrictWindow D C (baseLength (trials j)) x (localTrace D)

theorem Propagation.remainder (T : Propagation hn hR U C x) :
    Remainder hn hR (trials_pos j) C x := by
  have hL : 0 < baseLength (trials j) := (family (trials_pos j)).pos
  let F := fun (D : Circuit 6 3) (h s : ℝ) =>
    average (baseLength (trials j)) (T.localTrace D h s) -
      main C (baseLength (trials j)) D h (s • x)
  have he (D : Circuit 6 3) (hD : D ∈ U.pool) : Rate 1 (F D) :=
    (T.strict D hD).integral hL
  have hr := T.split.add ((Rate.sum U.pool F he).lower (show (3:ℝ)/4 ≤ 1 by norm_num))
  simp only [F,Finset.sum_sub_distrib,U.principal,sub_add_sub_cancel] at hr
  exact hr

def Windows (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ (C : Cutoff) (U : Routes j), Away C ∧
    ∀ x, Nonempty (Propagation hn hR U C x)

theorem Windows.expansion (H : Windows hn hR) : Expansion hn hR := by
  intro j
  obtain ⟨C,U,hc,h⟩ := H j
  exact ⟨C,hc,fun x => (h x).some.remainder⟩

theorem Windows.closed (H : Windows hn hR) : Physical.Bounds hn hR := H.expansion.closed

end Polygon.Hexagon.Packet
