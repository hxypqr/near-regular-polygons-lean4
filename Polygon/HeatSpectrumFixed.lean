import Polygon.HeatSpectrumJoint

/-! # A single spectral cutoff for all admissible exponents

The first estimate at any admissible positive exponent puts the competitor
in any subsequently prescribed neighbourhood when the error is small enough.
This localization does not increase the number of eigenvalues. -/
noncomputable section
namespace Polygon
open Metric Real Filter Topology
variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FixedSpectrum (n : ℕ) (R : Body) : Prop :=
  ∃ J : ℕ, 0 < J ∧ ∀ α, Exponent n α → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ P K, NGon n P → gap P R < ε → ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε → Matches P K J δ →
      ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ ^ α

lemma gap_via (K P R : Body) (e : Plane ≃ᵢ Plane) :
    gap K R ≤ hausdorffDist (e '' P.pts) K.pts + gap P R := by
  obtain ⟨f,hf⟩ := gap_attained P R
  let g := e.symm.trans f
  have ht := hausdorffEDist_ne_top_of_nonempty_of_bounded (K.nonempty.image g)
    (P.nonempty.image f) (K.compact.image g.continuous).isBounded
    (P.compact.image f.continuous).isBounded
  refine (gap_le K R g).trans ((hausdorffDist_triangle ht).trans_eq ?_)
  have he : g '' (e '' P.pts) = f '' P.pts := by
    rw [Set.image_image]
    simp [g]
  rw [hf,← he,hausdorffDist_image g.isometry,hausdorffDist_comm]

theorem Stability.fixed_localize {β : ℝ} (h : Stability n R β) (hβ : 0 < β) :
    ∃ J : ℕ, 0 < J ∧ ∀ s > (0:ℝ), ∃ u > (0:ℝ),
      ∀ P K, NGon n P → gap P R < u → ∀ δ : ℝ, 0 ≤ δ → δ ≤ u →
        Matches P K J δ → gap K R < s := by
  obtain ⟨ε,C,J,hε,hC,hJ,h₀⟩ := h
  refine ⟨J,hJ,fun s hs => ?_⟩
  have hl : Tendsto (fun x : ℝ => C * x^β + x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Continuous (fun x : ℝ => C * x^β + x) := by fun_prop (disch:=positivity)
    simpa [Real.zero_rpow hβ.ne'] using (hh.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  obtain ⟨u,hu,hu'⟩ := ((hl.eventually (gt_mem_nhds hs)).and
    (Ioo_mem_nhdsGT hε)).exists
  refine ⟨u,hu'.1,?_⟩
  intro P K hp hx δ hd hd' hm
  obtain ⟨e,he⟩ := h₀ P K hp (hx.trans hu'.2) δ hd (hd'.trans hu'.2.le) hm
  exact (gap_via K P R e).trans_lt ((add_le_add
    (he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hd' hβ.le) hC.le)) hx.le).trans_lt hu)

theorem fixed_spectrum [FiniteDimensional ℝ E] (hn : 3 ≤ n) (hR : Regular n R)
    (S : SpectrumFacts) (B : CompactInputs R) (A : ErosionInputs n R)
    (D : Chart n R E) (cuts : D.CutLimits) (G : Geometry D)
    (H : ∀ α : ℝ, Exponent n α → Stability n R α) : FixedSpectrum n R := by
  obtain ⟨β,hβ⟩ := HeatSample.admissible_exponent hn
  obtain ⟨I,hI,hlocal⟩ := (H β hβ).fixed_localize hβ.1
  obtain ⟨r,C,J,hr,hC,_,control⟩ :=
    D.global_cost S cuts B (regular_unique hn hR A) zero_lt_one
  refine ⟨max I J,hI.trans_le (le_max_left _ _),fun α ha => ?_⟩
  obtain ⟨s, L, hs, hL, hcut⟩ := G.cut α ha.1 ha.2.2
  obtain ⟨u, hu, hq⟩ := D.close_uniform G.radius
  obtain ⟨v,hv,hv'⟩ := hlocal _ (lt_min hs hu)
  let ε := min v r
  have hε := lt_min hv hr
  have hG := G.pos
  refine ⟨min (min ε G.r) 1, G.C * C ^ (1/(n:ℝ)) + L * C ^ α,
    lt_min (lt_min hε G.radius) zero_lt_one, by positivity, ?_⟩
  intro P K hP hp δ hδ hd hm
  have hp' := lt_min_iff.mp (lt_min_iff.mp hp).1
  have hd' := le_min_iff.mp hd
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hp'.1
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp (le_min_iff.mp hd'.1).1
  have hk := hv' P K hP hr₁ δ hδ hd₁ (hm.mono (le_max_left _ _))
  have hc := (control P K hP hr₂ δ hδ hd₂ (hm.mono (le_max_right _ _))).2
  obtain ⟨hsK, huK⟩ := lt_min_iff.mp hk
  obtain ⟨e, hpoly⟩ := G.polygon _ _ hP (D.polygon K) hp'.2 (hq K huK)
  have hpos := D.loss_nonneg S K
  have hn' : (0:ℝ) < n := by positivity
  have ht := hausdorffEDist_ne_top_of_nonempty_of_bounded (P.nonempty.image e)
    (D.Q K).nonempty (P.compact.image e.continuous).isBounded (D.Q K).compact.isBounded
  refine ⟨e, (hausdorffDist_triangle ht).trans ?_⟩
  rw [add_mul]
  apply add_le_add
  · refine hpoly.trans ?_
    have hz : ‖D.p (D.Q K) - D.p P‖ ≤ C * δ :=
      (le_add_of_nonneg_left hpos).trans hc
    calc
      _ ≤ G.C * (C * δ) ^ (1/(n:ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hz (by positivity)) hG.le
      _ ≤ _ := by
        rw [Real.mul_rpow hC.le hδ, ← mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases hδ.eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow (by positivity : 1/(n:ℝ) ≠ 0),
            Real.zero_rpow ha.1.ne']
        exact Real.rpow_le_rpow_of_exponent_ge h0 hd'.2 ha.2.1
  · refine (hcut K hsK).trans ?_
    have hb : loss D.Q K ≤ C * δ := (le_add_of_nonneg_right (norm_nonneg _)).trans hc
    rw [mul_assoc, ← Real.mul_rpow hC.le hδ]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos hb ha.1.le) hL.le

end Polygon

