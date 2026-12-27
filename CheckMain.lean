import Polygon

/-! # Readable checks of the quantified conclusions

Run with lake env lean CheckMain.lean. These examples unfold the observations
and make the domain of the competitor and the order of quantifiers explicit.
Eigenvalues are indexed from zero. -/

open Polygon Metric Set
variable {n : ℕ} {R : Body} {b : ℝ}

-- Unconditional. The second domain can be any convex body.
example (hn : 3 ≤ n) (hl : n ≤ 4) (hR : Regular n R) :
    ∃ ε > 0, ∀ P K, NGon n P → gap P R < ε →
      (∀ j : ℕ, eigen P j = eigen K j) → Congruent P K := by
  obtain ⟨ε,hε,h⟩ := (low_complete hn hl hR zero_lt_one).1.1
  exact ⟨ε,hε,fun P K hp hx he => h P K hp hx (funext he)⟩

-- Unconditional. The 4n version is available from the first conjunct as well.
example (hn : 3 ≤ n) (hl : n ≤ 4) (hR : Regular n R) (hb : 0 < b) :
    ∃ t : Fin (4*n-2) → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
    ∃ J : ℕ, 0 < J ∧ ∀ α : ℝ, 0 < α → α < ((n:ℝ)-2)/(2*n) →
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ P K : Body, NGon n P → gap P R < r →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
      ((∀ i, |heat P (t i) - heat K (t i)| ≤ δ) ∨
       (∀ j < J, |eigen P j - eigen K j| ≤ δ)) →
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ^α := by
  obtain ⟨t,hi,ht,J,hJ,h⟩ := (low_complete hn hl hR hb).2.1.2.1
  exact ⟨t,hi,ht,J,hJ,fun α ha hu => h α (low_exponent hn hl ha hu)⟩

-- Conditional. The polygonal rank is an explicit hypothesis.
example [NeZero n] (hn : 5 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (rank : RankInput (by omega) hR) :
    ∃ t : Fin (4*n) → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
    ∃ J : ℕ, 0 < J ∧ ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ P K : Body, NGon n P → gap P R < r → ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
      ((∀ i, |heat P (t i) - heat K (t i)| ≤ δ) ∨
       (∀ j < J, |eigen P j - eigen K j| ≤ δ)) →
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ^(1/(n:ℝ)) := by
  obtain ⟨t,hi,ht,J,hJ,h⟩ := (rank_complete (by omega) hR hb rank).2.1
  exact ⟨t,hi,ht,J,hJ,h _ (sharp_exponent hn)⟩

#check Polygon.joint_corner_counterexample
#check Polygon.spatial_complete
#print axioms Polygon.low_complete
#print axioms Polygon.joint_corner_counterexample
#print axioms Polygon.spatial_complete


-- Conditional hexagon case, with the measured multiplicities proved internally.
example (hR : Regular 6 R) (hb : 0 < b)
    (hw : Transfer.NormalForm.Sectors.HexBlockComparison (by decide) hR) :
    ∃ t : Fin 24 → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
    ∃ J : ℕ, 0 < J ∧ ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ P K : Body, NGon 6 P → gap P R < r → ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
      ((∀ i, |heat P (t i) - heat K (t i)| ≤ δ) ∨
       (∀ j < J, |eigen P j - eigen K j| ≤ δ)) →
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ^(1/(6:ℝ)) := by
  obtain ⟨t,hi,ht,J,hJ,h⟩ := (hexagon_block_complete hR hb hw).2.1
  exact ⟨t,hi,ht,J,hJ,h _ (by simpa using sharp_exponent (by decide : 5 ≤ 6))⟩

#check Polygon.block_complete
#print axioms Polygon.hexagon_block_complete
