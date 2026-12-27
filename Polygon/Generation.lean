import Polygon.Orbit
import Polygon.HexagonRank
import Polygon.JetSpan
import Polygon.SquareVerified
import Polygon.Transfer
import Polygon.WaveMirrorIsolation

/-! Four routes to the rank condition in the finite-cluster atlas.
All spectral realizations of the algebraic rows are hypotheses. -/
noncomputable section
namespace Polygon
open Set Filter Topology Real
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ U] in
private lemma onto_span {V : Type} [AddCommGroup V] [Module ℝ V] (a : ℝ → U)
    (e : V ≃ₗ[ℝ] U) (S : Set V) (hS : Submodule.span ℝ S = ⊤)
    (h : ∀ w ∈ S, e w ∈ Submodule.span ℝ (a '' Ioi 0)) :
    Submodule.span ℝ (a '' Ioi 0) = ⊤ := by
  let T := (Submodule.span ℝ (a '' Ioi 0)).comap e.toLinearMap
  have hi : Submodule.span ℝ S ≤ T := Submodule.span_le.mpr (fun _ hw => h _ hw)
  rw [hS] at hi
  apply top_unique
  intro u _
  obtain ⟨v, rfl⟩ := e.surjective u
  exact hi (Submodule.mem_top (x := v))

open Triangle Square Hexagon in
inductive Generation (a : ℝ → U) : ℕ → Prop where
  | triangle (e : Jet ≃ₗ[ℝ] U) (L A d : ℝ)
      (hl : 0 < L) (ha : 0 < A) (hd : 0 < d)
      (h : JetSpan.Expansion (e.symm ∘ a) (Triangle.area L A)
        ((-√π/2) • Triangle.perimeter) ((4*π) • Triangle.corner) d) :
      Generation a 3
  | square (e : Row ≃ₗ[ℝ] U) (l : ℝ) (p : Fin 5 → ℝ) (w w' : Fin 3 → ℝ)
      (h : ∀ r ∈ ({areaRow, perimeterRow l p,
        evenRow (splittingL 1 3 / stretch 1 3),
        evenRow (splittingL 2 4 / stretch 2 4),
        evenRow (splittingL 1 5 / stretch 1 5),
        oddRow (Kmixed 1 2 / off (1:ℕ) (2:ℕ)) w,
        oddRow (Kmixed 1 4 / off (1:ℕ) (4:ℕ)) w'} : Set Row),
        e r ∈ Submodule.span ℝ (a '' Ioi 0)) : Generation a 4
  | hexagon {R : Type} [CommRing R] (reduce : R →+* ZMod 10009) (embed : R →+* ℂ)
      (M : ∀ i, Matrix (Fin (width i)) (Fin (width i)) R)
      (hinj : Function.Injective embed)
      (h : ∀ i, (M i).map reduce = Hexagon.matrix (width i) (block i))
      (pick : ∀ L : U →ₗ[ℝ] ℝ, L ≠ 0 → Σ i, TopPart i)
      (hw : ∀ L hL, (∀ t, 0 < t → L (a t) = 0) →
       ((M (pick L hL).1).map embed).mulVec (pick L hL).2.v = 0) :
      Generation a 6
  | mirror {n : ℕ} [NeZero n] (hn : 5 ≤ n) (hn' : n ≠ 6)
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (D : Mirror.Edges n V) {k : ℕ} (P : Wave.Presentation V U k)
      (constant : P.project 1 = 0)
      (T : HeatSpan.Expansion a k)
      (isolation : ∀ d, 0 < d → d ≤ k → Wave.TraceIsolation T P D d) : Generation a n
  | residue {n : ℕ} [NeZero n] (hn : 5 ≤ n) (hn' : n ≠ 6)
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (D : Mirror.Edges n V) {k : ℕ} (P : Wave.Presentation V U k)
      (constant : P.project 1 = 0)
      (c : ∀ d, 0 < d → d ≤ k → Wave.Configuration D d)
      (final : ∀ d hd hk, ∀ choice,
        Nonempty (Wave.FinalResidue P a d ((c d hd hk).total choice))) : Generation a n

theorem Generation.span {n : ℕ} {a : ℝ → U} (hc : Generation a n) :
    Submodule.span ℝ (a '' Ioi 0) = ⊤ := by
  cases hc with
  | triangle e L A d hl ha hd h =>
    refine onto_span a e ((e.symm ∘ a) '' Ioi 0)
      (JetSpan.triangle_span hl ha h hd self_mem_nhdsWithin) ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
    exact Submodule.subset_span ⟨t,ht,rfl⟩
  | square e l p w w' h =>
    exact onto_span a e _ (Square.square_jet_span l p w w') h
  | hexagon r e M hi h pick hw => exact Hexagon.rows_span r e M hi h a pick hw
  | mirror hn hn' D P hc T hi => exact Wave.rank_from_traces T hn hn' hc hi
  | residue hn hn' D P hc c final =>
    exact Wave.positive_rows hn hn' hc
      (fun d hd hk => Wave.isolated_of_final (c d hd hk) (final d hd hk))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {R : Body} {n : ℕ}
def Atlas.chart (D : Atlas n R E) (h : Generation D.a n) : Chart n R E :=
  ⟨D, h.span⟩

end Polygon
