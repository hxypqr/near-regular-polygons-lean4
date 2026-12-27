import Polygon.CapacitySmoothFrames
import Polygon.CapacityConcreteEdge

/-! The physical local test is needed only for smooth cutoffs whose
support is compactly contained in the side interval. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Side Clusters OrbitMark
open scoped Topology ContDiff

attribute [local instance] separable

variable {A R : Body} [CompactSpace A.pts] {P K : ℕ → Body} {n : ℕ} {q : ℝ → ℝ}

def SmoothEdge (hn : 3 ≤ n) (hR : Regular n R) (S : Family A R P K)
    (F : Frames n R K) (q : ℝ → ℝ) : Prop :=
  ∀ i, ∀ a c : ℝ, 0 < a → a < c → c < 1 →
    ∃ (X Z : ℕ → ℝ → ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧
      Gradients (fun _ => 1) X Z (fun x => q (fold x)) a c ∧
      ∀ d ∈ Ioo (0:ℝ) ρ,
      let f := fun k => height (F.bodies i k)
      let E := fun k => (model A).e ∘ frame (F.c i k) (F.v i k)
      (∀ᶠ k in atTop, ∀ᵐ p ∂(volume.prod volume).restrict (Ioc a c ×ˢ Ioc (0:ℝ) d),
        ((S.spaces.pair k).outerMode 0).val (frame (F.c i k) (F.v i k) p) =
          X k p.1 p.2 • Side.turn (F.v i k) - Z k p.1 p.2 • F.v i k) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo a c →
        ∃ (t : C(A.pts,ℝ)) (u : ℕ → C(A.pts,ℝ)), Tendsto u atTop (𝓝 t) ∧
          (∀ y, t (boundaryMap S.container y) = ((Side.layout hn hR).sides i).indicator (χ ∘ (Side.layout hn hR).coord i) y) ∧
          LocalTest (C := S.spaces.data) (model A).calculus (model A).e u f (F.c i) (F.v i) (fun k => aligned (K k) R) a c d ∧
          ∀ᶠ k in atTop, ∀ p ∈ Ioc a c ×ˢ Ioc 0 d, u k (E k p) = χ p.1


theorem SmoothEdge.frames {hn : 3 ≤ n} {hR : Regular n R} {S : Family A R P K} {F : Frames n R K}
    (h : SmoothEdge hn hR S F q) :
    SmoothFrames (C := S.spaces.data) hn hR F (model A).calculus (boundaryMap S.container) q := by
  intro i a c ha hac hc
  obtain ⟨X,Z,ρ,hρ,hg,hm⟩ := h i a c ha hac hc
  let D := (model A).calculus
  let e := (model A).e
  let f := fun k => height (F.bodies i k)
  let G := fun k => squared 1 (X k) (Z k)
  let E := fun k => e ∘ frame (F.c i k) (F.v i k)
  have hs : Sections (F.bodies i) := F.sections i
  obtain ⟨r,hr,hp⟩ := hs.panel_eq ha hac hc E G
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hρ hr)
  obtain ⟨hν,ht⟩ := hm d ⟨hd,(lt_min_iff.mp hd').1⟩
  have hu := hp d ⟨hd,(lt_min_iff.mp hd').2⟩
  let ν := fun k => residue e (D.field ((S.spaces.pair k).missing 0))
    (F.c i k) (F.v i k) (aligned (K k) R) a c d
  have hh : ∀ᶠ k in atTop, Panel D ((S.spaces.pair k).missing 0) (E k) (ν k) (G k) (f k) a c := by
    filter_upwards [hu,hν,F.support i] with k hk hν' hv
    refine ⟨(model A).meas.comp (frame_cont ..).measurable,
      fun _ _ => by unfold G squared; positivity,?_⟩
    rw [hk.1]
    apply ((model A).acts.planar (model A).meas).panel
      (S.inner_domain (model A) k).zero 0 (model A).meas hv.2.1
    exact ae_mono (Measure.restrict_mono sdiff_subset le_rfl) hν'
  have hf := (F.contacts i).compact ha hac hc
  refine ⟨fun _ => 1,X,Z,hg,?_,?_⟩
  · filter_upwards [hh,hf,hg.field.cont] with k hk hfk hgk
    exact hk.bound hac.le hfk.1 hfk.2 hgk
  intro χ hχ hχ'
  obtain ⟨t,u,hu',hb',hT,heq⟩ := ht χ hχ hχ'
  refine ⟨t,u,_,hu',hb',hT.chart (model A).meas ((F.support i).mono fun _ h => h.2.1),?_⟩
  filter_upwards [hh,hf,hg.field.cont,hu,heq] with k hk hfk hgk hpk heq'
  exact hk.test hac.le hfk.1 hfk.2 hgk (u := u k) (χ := χ)
    (fun p hy => heq' p (hpk.2 hy))

end Polygon.Capacity.Dirichlet
