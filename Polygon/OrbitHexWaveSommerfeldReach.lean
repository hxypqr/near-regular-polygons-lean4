import Polygon.OrbitHexWaveSommerfeldSeparated

/-! For finitely many compact masks, choose one positive time tolerance
which excludes every non-reachable pair for the exact centre time. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Filter Topology Set

def Reach (m n : FilterMask) (R : ℝ) : Prop :=
  ∃ x ∈ tsupport m.f, ∃ y ∈ tsupport n.f, dist y x ≤ R

private lemma margin {X : Type} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {f : X → ℝ} (hf : ContinuousOn f s) {R : ℝ}
    (hg : ∀ x ∈ s, R < f x) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x ∈ s, R+δ ≤ f x := by
  by_cases he : s.Nonempty
  · obtain ⟨z,hz,hz'⟩ := hs.exists_isMinOn he hf
    filter_upwards [(eventually_lt_nhds (sub_pos.mpr (hg z hz))).filter_mono
      nhdsWithin_le_nhds] with δ hδ x hx
    exact (show R+δ ≤ f z by linarith).trans (hz' hx)
  exact Eventually.of_forall fun _ x hx => (he ⟨x,hx⟩).elim

lemma reach_eventually {m n : FilterMask}
    (hm : HasCompactSupport m.f) (hn : HasCompactSupport n.f) (R : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ¬ Gap m n (R+δ) → Reach m n R := by
  by_cases h : Reach m n R
  · exact Eventually.of_forall (fun _ _ => h)
  let U := tsupport m.f ×ˢ tsupport n.f
  have hf : ContinuousOn (fun z : Plane × Plane => dist z.2 z.1) U :=
    (continuous_snd.dist continuous_fst).continuousOn
  have he := margin (hm.isCompact.prod hn.isCompact) hf (R:=R)
    (fun z hz => lt_of_not_ge (fun hu => h ⟨z.1,hz.1,z.2,hz.2,hu⟩))
  filter_upwards [he] with δ hδ hg
  exfalso
  apply hg
  intro x y hx hy
  exact hδ (x,y) ⟨subset_tsupport m.f hx,subset_tsupport n.f hy⟩

namespace Charts

lemma Layout.tolerance (A : Layout) (hm : ∀ i, HasCompactSupport (A.m i).f)
    {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧
      (∀ i j, ¬ Gap (A.m i) (A.m j) (|t|+δ) → Reach (A.m i) (A.m j) |t|) ∧
      (∀ i j, ¬ Gap (A.m i) (A.m j) (|0|+δ) → Reach (A.m i) (A.m j) 0) := by
  have he (R : ℝ) : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j,
      ¬ Gap (A.m i) (A.m j) (R+δ) → Reach (A.m i) (A.m j) R :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => reach_eventually (hm i) (hm j) R
  obtain ⟨δ,⟨hd,hb⟩,h₁,h₂⟩ := (((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    ((eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds)).and ((he |t|).and (he 0))).exists
  rw [abs_zero]
  exact ⟨δ,hd,hb.le,h₁,h₂⟩

end Charts
end Polygon.Hexagon.Packet.Spectral

