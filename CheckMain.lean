import Polygon

/-! # Readable checks of the quantified conclusions

Run with lake env lean CheckMain.lean. These examples unfold the observations
and make the domain of the competitor and the order of quantifiers explicit.
Eigenvalues are indexed from zero. -/

open Polygon Metric Set
variable {n : ℕ} {R : Body} {b : ℝ}

-- All n ≥ 3. The reference polygon is constructed in the proof.
example (hn : 3 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P K : Set Plane,
      IsCompact P → Convex ℝ P → (interior P).Nonempty →
      (P.extremePoints ℝ).Finite → (P.extremePoints ℝ).ncard = n →
      (∃ e : Plane ≃ᵢ Plane,
        hausdorffDist (e '' P) (convexHull ℝ (range (vertex n))) < ε) →
      IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∀ j : ℕ, dirichlet P j = dirichlet K j) →
      ∃ e : Plane ≃ᵢ Plane, e '' P = K :=
  hear_near_regular n hn

example (hn : 5 ≤ n) (hR : Regular n R) (hb : 0 < b) :
    ∃ t : Fin (4*n) → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
    ∃ J : ℕ, 0 < J ∧ ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ P K : Body, NGon n P → gap P R < r → ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
      ((∀ i, |heat P (t i) - heat K (t i)| ≤ δ) ∨
       (∀ j < J, |eigen P j - eigen K j| ≤ δ)) →
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ^(1/(n:ℝ)) :=
  high_fixed hn hR hb

example (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b) :
    ∃ t : Fin (4*n) → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
      ∀ α, 0 < α → (GlobalConvexHeat n R t α ↔ Exponent n α) ∧
        (LocalConvexHeat n R t α ↔ Exponent n α) :=
  all_heat_range hn hR hb

example [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (k : ℕ) (I : Set ℝ) (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Submodule.span ℝ (HeatJetSpan.raw hn hR k '' I) = HeatJetSpan.polynomials n k :=
  HeatJetSpan.all_degrees hn hR h₅ h₆ k ho hi hp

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

open OrbitMark OrbitFactor HeatSample Filter Topology MeasureTheory

-- Almost every triple in a prescribed open positive time set works
-- simultaneously for all germs. The factor is analytic at the observed data.
example (hR : Regular 3 R) (I : Set ℝ) (ho : IsOpen I) (hp : I ⊆ Ioi 0) (hi : I.Nonempty) :
    ∀ᵐ t : Fin 3 → ℝ ∂volume.restrict {t : Fin 3 → ℝ | ∀ i, t i ∈ I},
      Function.Injective t ∧
      ∀ f : space 3 → ℝ, AnalyticAt ℝ f 0 →
        (∀ g, ∀ᶠ x in 𝓝 (0 : space 3), f (action 3 g x) = f x) →
        ∃ ψ : (Fin 3 → ℝ) → ℝ, AnalyticAt ℝ ψ (fun i => heat (body (by decide) hR 0) (t i)) ∧
          ∀ᶠ x in 𝓝 (0 : space 3), f x = ψ (fun i => heat (body (by decide) hR x) (t i)) := by
  filter_upwards [((triangle_germs hR).2.2.2.2 I ho hp hi).1] with t ht
  exact ⟨ht.1,ht.2.2.2⟩

-- Seven is necessary even when the scalar analytic data can be chosen freely.
example (hR : Regular 4 R) {k : ℕ} (a : space 4 → Fin k → ℝ) (ha : AnalyticAt ℝ a 0)
    (hi : ∀ g, ∀ᶠ x in 𝓝 (0 : space 4), a (action 4 g x) = a x)
    (hg : ∀ f : space 4 → ℝ, AnalyticAt ℝ f 0 →
      (∀ g, ∀ᶠ x in 𝓝 (0 : space 4), f (action 4 g x) = f x) →
      ∃ ψ : (Fin k → ℝ) → ℝ, AnalyticAt ℝ ψ (a 0) ∧
        ∀ᶠ x in 𝓝 (0 : space 4), f x = ψ (a x)) : 7 ≤ k :=
  (square_germs hR).2.2.2.1 k a ⟨ha,hi,hg⟩

-- The degree k is independent of n. The missing wave estimate is quantified
-- separately at every positive order through k.
open Transfer.Shear.Core in
example [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (k : ℕ)
    (ha : ∀ d, 0 < d → d ≤ k → Arms.AxisAt h₅ h₆ (Arms.physicalWords_spec h₅) hn hR d)
    (I : Set ℝ) (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Ioi 0) (f : space n → ℝ) :
    f ∈ Submodule.span ℝ ((fun t => Wave.jet k (fun x => heat (body hn hR x) t)) '' I) ↔
      Grid.Degree k f ∧ ∀ g, f ∘ action n g = f := by
  change f ∈ Submodule.span ℝ (HeatJetSpan.raw hn hR k '' I) ↔ _
  rw [HeatJetSpan.axis_span k ha ho hi hp]
  exact HeatJetSpan.mem_polynomials

#print axioms Polygon.triangle_germs
#print axioms Polygon.square_germs
#print axioms Polygon.HeatJetSpan.axis_span
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.passage_packets

-- Compactness for an arbitrary sequence from just the first two eigenvalues.
example (K : ℕ → Body) (M δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ᶠ i in atTop, eigen (K i) 0 ≤ M ∧ δ ≤ eigen (K i) 1 - eigen (K i) 0) :
    ∃ W : Body, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => gap (K (φ i)) W) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun i => eigen (K (φ i)) j) atTop (𝓝 (eigen W j)) :=
  two_mode_compact K hδ hs

#print axioms Polygon.two_mode_diameter
#print axioms Polygon.two_mode_compact
#print axioms Polygon.Trials.Slab.sharp_minimum_width

-- Section 3. Test the raw heat coefficient on any analytic curve of
-- marked shapes. The cutoff and Taylor order are independent.
open Real CornerRate Tail Asymptotics in
example [NeZero n] (hn : 3 ≤ n) (hR : Regular n R)
    (p : ℝ → space n) (hp : AnalyticAt ℝ p 0) (hp0 : p 0 = 0)
    (k : ℕ) (c : ℝ) (hc : 0 < c) (hcut : c < (regularCut n)^2) :
    (fun t => Wave.coeff (fun s => heat (body hn hR (p s)) t) k -
      (t⁻¹ • ((4*π)⁻¹ • Wave.coeff (fun s => area (body hn hR (p s))) k) +
        (√t)⁻¹ • ((-(8*√π)⁻¹) • Wave.coeff (fun s => perimeter (body hn hR (p s))) k) +
        Wave.coeff (fun s => Fan.angleCoeff (p s)) k))
        =O[𝓝[>] (0:ℝ)] (fun t => Real.exp (-c/t)) :=
  ShapeRate.curve_expansion hn hR hc hcut hp hp0 k

#print axioms Polygon.ShapeRate.curve_rate
#print axioms Polygon.ShapeRate.curve_expansion
#print axioms Polygon.ShapeRate.geometric_jet_span

-- Conditional on the local smooth covers, with no rank assumption.
example [NeZero n] (hn : 5 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, Transfer.NormalForm.Sectors.HexCover (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6), Transfer.Shear.Core.Arms.MobileData h₅ h₆
      (Transfer.Shear.Core.Arms.physicalWords_spec h₅) (by omega) hR) :
    ∃ t : Fin (4*n) → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
    ∃ J : ℕ, 0 < J ∧ ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ P K : Body, NGon n P → gap P R < r → ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
      ((∀ i, |heat P (t i) - heat K (t i)| ≤ δ) ∨
       (∀ j < J, |eigen P j - eigen K j| ≤ δ)) →
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ^(1/(n:ℝ)) := by
  obtain ⟨t,hi,ht,J,hJ,h⟩ := (mobile_complete (by omega) hR hb hw hg).2.1
  exact ⟨t,hi,ht,J,hJ,h _ (sharp_exponent hn)⟩

#print axioms Polygon.mobile_complete
#print axioms Polygon.hexagon_mobile_complete
