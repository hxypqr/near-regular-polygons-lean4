import Polygon.Compact

/-! Blaschke selection after centering an inscribed disk. The uniform
inradius from the strip estimate is a separate input. -/
noncomputable section
namespace Polygon
open Metric Set Topology Filter TopologicalSpace

abbrev Shape := NonemptyCompacts Plane

namespace Selection
variable {A : ℕ → Shape} {S : Shape}

theorem approx (h : Tendsto A atTop (𝓝 S)) {x : Plane} (hx : x ∈ S) :
    ∃ y : ℕ → Plane, (∀ i, y i ∈ A i) ∧ Tendsto y atTop (𝓝 x) := by
  have he (i) := exists_dist_lt_of_hausdorffDist_lt' hx
    (show hausdorffDist (A i : Set Plane) S < dist (A i) S + step i from
      lt_add_of_pos_right _ (step_pos i))
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (A i).nonempty S.nonempty
      (A i).isCompact.isBounded S.isCompact.isBounded)
  choose y hy hd using he
  refine ⟨y, hy, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hl := (tendsto_iff_dist_tendsto_zero.mp h).add step_lim
  rw [add_zero] at hl
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (hd i).le) hl

theorem limit_mem (h : Tendsto A atTop (𝓝 S)) {x : Plane} {y : ℕ → Plane}
    (hy : ∀ i, y i ∈ A i) (hl : Tendsto y atTop (𝓝 x)) : x ∈ S := by
  have he (i) := exists_dist_lt_of_hausdorffDist_lt (hy i)
    (show hausdorffDist (A i : Set Plane) S < dist (A i) S + step i from
      lt_add_of_pos_right _ (step_pos i))
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (A i).nonempty S.nonempty
      (A i).isCompact.isBounded S.isCompact.isBounded)
  choose w hw hd using he
  apply S.isCompact.isClosed.mem_of_tendsto (b := atTop) (f := w) _ (Eventually.of_forall hw)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := ((tendsto_iff_dist_tendsto_zero.mp h).add step_lim).add
    (tendsto_iff_dist_tendsto_zero.mp hl)
  rw [add_zero,add_zero] at ht
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro i
  exact (dist_triangle (w i) (y i) x).trans
    (add_le_add ((dist_comm _ _).trans_le (hd i).le) le_rfl)

theorem convex_limit (h : Tendsto A atTop (𝓝 S)) (hc : ∀ i, Convex ℝ (A i : Set Plane)) :
    Convex ℝ (S : Set Plane) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨v,hv,lv⟩ := approx h hx
  obtain ⟨w,hw,lw⟩ := approx h hy
  exact limit_mem h (fun i => hc i (hv i) (hw i) ha hb hab)
    ((lv.const_smul a).add (lw.const_smul b))

def centered (K : Body) (c : Plane) : Shape :=
  ⟨⟨IsometryEquiv.addLeft (-c) '' K.pts, K.compact.image (IsometryEquiv.addLeft (-c)).continuous⟩,
    K.nonempty.image _⟩

lemma recenter {K : Body} {c : Plane} {r : ℝ} (hr : 0 < r)
    (h : ball c r ⊆ K.pts) :
    ball (0 : Plane) r ⊆ (centered K c : Set Plane) ∧
    (centered K c : Set Plane) ⊆ closedBall (0 : Plane) (diam K.pts) := by
  constructor
  · intro x hx
    refine ⟨c+x, h ?_, ?_⟩
    · simpa [mem_ball, dist_eq_norm] using hx
    · change -c+(c+x) = x
      abel
  · rintro _ ⟨x,hx,rfl⟩
    change dist (-c+x) 0 ≤ _
    rw [dist_zero_right, add_comm, ← sub_eq_add_neg, ← dist_eq_norm]
    exact dist_le_diam_of_mem K.compact.isBounded hx (h (mem_ball_self hr))

theorem blaschke (K : ℕ → Body) (D r : ℝ) (hr : 0 < r)
    (c : ℕ → Plane) (hi : ∀ i, ball (c i) r ⊆ (K i).pts)
    (hd : ∀ i, diam (K i).pts ≤ D) :
    ∃ W φ, StrictMono φ ∧ Approaches (K ∘ φ) W := by
  let A := fun i => centered (K i) (c i)
  have hb (i) : (A i : Set Plane) ⊆ closedBall 0 D :=
    (recenter hr (hi i)).2.trans (closedBall_subset_closedBall (hd i))
  obtain ⟨S,_,φ,hφ,h⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0 : Plane) D)).tendsto_subseq (x := A) hb
  have hs : ball (0 : Plane) r ⊆ (S : Set Plane) := fun x hx =>
    limit_mem h (y := fun _ => x) (fun i => (recenter hr (hi (φ i))).1 hx)
      tendsto_const_nhds
  let W : Body := ⟨S,S.isCompact,convex_limit h
    (fun i => (K (φ i)).convex.translate (-(c (φ i)))),
    ⟨0, interior_maximal hs isOpen_ball (mem_ball_self hr)⟩⟩
  refine ⟨W,φ,hφ,?_⟩
  exact squeeze_zero (fun i => gap_nonneg _ _)
    (fun i => gap_le _ _ (IsometryEquiv.addLeft (-(c (φ i)))))
    (tendsto_iff_dist_tendsto_zero.mp h)

def Inradius : Prop :=
  ∀ M : ℝ, ∃ r > 0, ∀ K : Body, eigen K 0 ≤ M → ∃ c : Plane, ball c r ⊆ K.pts

theorem select (hi : Inradius) (K : ℕ → Body) (M D : ℝ)
    (h : ∀ᶠ i in atTop, eigen (K i) 0 ≤ M ∧ diam (K i).pts ≤ D) :
    ∃ W φ, StrictMono φ ∧ Approaches (K ∘ φ) W := by
  obtain ⟨r,hr,hb⟩ := hi M
  obtain ⟨φ,hφ,h'⟩ := extraction_of_frequently_atTop h.frequently
  choose c hc using fun i => hb _ (h' i).1
  obtain ⟨W,ψ,hψ,hw⟩ := blaschke (K ∘ φ) D r hr c hc (fun i => (h' i).2)
  exact ⟨W,φ ∘ ψ,hφ.comp hψ,hw⟩

end Selection
end Polygon
