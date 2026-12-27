import Polygon.SharpTruncateCut
import Polygon.SharpTruncateExample
import Polygon.Main

/-! # Impossibility at the corner exponent
The obstruction holds for every order. In orders three and four it
excludes exactly the missing endpoint for finite spectral observations. -/
noncomputable section
namespace Polygon
open Capacity Capacity.Dirichlet Sharp.Truncate
variable {n : ℕ} {R : Body}

lemma corner_critical {ν : ℝ} (hn : 3 ≤ n) (hν : (n:ℝ)/(n-2) < ν) :
    1/(2*ν) < ((n:ℝ)-2)/(2*n) := by
  have h₁ : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 < (n:ℝ)-2 := by linarith
  have h₃ : 0 < ν := lt_trans (by positivity) hν
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [(div_lt_iff₀ h₂).mp hν]

theorem finite_corner_counterexample (hn : 3 ≤ n) (hR : Regular n R)
    {α ε δ C : ℝ} (hα : ((n:ℝ)-2)/(2*n) ≤ α)
    (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C) (J : ℕ) :
    ∃ (P K : Body) (d : ℝ), NGon n P ∧ gap P R < ε ∧ K.pts ⊆ P.pts ∧
      0 < d ∧ d < δ ∧ Matches P K J d ∧ C * d^α < gap P K := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨P,W,V,B,r,i,hP,hp,M,hν⟩ := Corner.sharp_model hn hR hε
  obtain ⟨D⟩ := basis (show P.pts ⊆ P.pts from Set.Subset.refl _)
  obtain ⟨b,hb,hg⟩ := linear_cuts M i
  obtain ⟨K,d,hd⟩ := finite_obstruction D (sector_decay M D i)
    (zero_lt_one.trans_le (M.low i)) J ((corner_critical hn hν).trans_le hα) hb hδ hC hg
  exact ⟨P,K,d,hP,hp,hd⟩

theorem finite_corner_obstruction (hn : 3 ≤ n) (hR : Regular n R)
    {α : ℝ} (hα : ((n:ℝ)-2)/(2*n) ≤ α) : ¬ Stability n R α := by
  rintro ⟨ε,C,J,hε,hC,_,hs⟩
  obtain ⟨P,K,d,hP,hp,_,hd,hd',hm,hg⟩ :=
    finite_corner_counterexample hn hR hα hε hε hC J
  obtain ⟨e,he⟩ := hs P K hP hp d hd.le hd'.le hm
  exact hg.not_ge ((gap_le P K e).trans he)

theorem finite_corner_endpoint (hn : 3 ≤ n) (hR : Regular n R) :
    ¬ Stability n R (((n:ℝ)-2)/(2*n)) :=
  finite_corner_obstruction hn hR le_rfl

end Polygon
