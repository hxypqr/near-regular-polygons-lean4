import Polygon.OrbitSquareSineProduct
import Polygon.OrbitSquareDomainMode

/-! Orthogonality and completeness in the mass pairing on the actual
regular square. The coordinate map preserves area on the square. -/
noncomputable section
namespace Polygon.Square.Domain
open Tail.Physical MeasureTheory Set
open scoped RealInnerProductSpace

variable {R : Body}

theorem coords_restricted (hR : Regular 4 R) :
    MeasurePreserving coords (volume.restrict R.pts) (volume.restrict Sine.box) := by
  refine ⟨coords.measurable, ?_⟩
  rw [← coords_preimage hR, ← coords.restrict_map, coords_volume.map_eq]

theorem wave_orthogonal (hR : Regular 4 R) {m n i j : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hi : 0 < i) (hj : 0 < j) :
    (∫ p in R.pts, wave m n p * wave i j p) = if m=i ∧ n=j then 1 else 0 :=
  ((coords_restricted hR).integral_comp' (fun z => Sine.tensor m n z * Sine.tensor i j z)).trans
    (Sine.tensor_orthogonal hm hn hi hj)

theorem wave_complete (hR : Regular 4 R) {f : Plane → ℝ} (hf : IntegrableOn f R.pts)
    (h : ∀ m n : ℕ, 0 < m → 0 < n → (∫ p in R.pts, f p * wave m n p) = 0) :
    f =ᵐ[volume.restrict R.pts] 0 := by
  let g := f ∘ coords.symm
  have he (p : Plane) : g (coords p) = f p := congrArg f (coords.symm_apply_apply p)
  have hi : IntegrableOn g Sine.box := by
    apply ((coords_restricted hR).integrable_comp_emb coords.measurableEmbedding).mp
    rwa [show g ∘ coords = f from funext he]
  have hz : g =ᵐ[volume.restrict Sine.box] 0 := by
    apply Sine.tensor_complete hi
    intro m n hm hn
    rw [← (coords_restricted hR).integral_comp' (fun z => g z * Sine.tensor m n z)]
    simp_rw [he]
    exact h m n hm hn
  filter_upwards [(coords_restricted hR).quasiMeasurePreserving.ae hz] with p hp
  exact (he p).symm.trans hp

lemma mode_pair (hR : Regular 4 R) (v : H R) (m n : ℕ) :
    ⟪embed R v, embed R (mode hR m n)⟫ = ∫ p in R.pts, embed R v p * wave m n p := by
  rw [L2.inner_def, ← integral_indicator R.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards [mode_embed hR m n] with p hp
  rw [Real.inner_apply, hp]
  by_cases h : p ∈ R.pts
  · rw [indicator_of_mem h, indicator_of_mem h]
  rw [indicator_of_notMem h, indicator_of_notMem h]; ring

theorem mode_orthogonal (hR : Regular 4 R) {m n i j : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hi : 0 < i) (hj : 0 < j) :
    ⟪embed R (mode hR m n), embed R (mode hR i j)⟫ = if m=i ∧ n=j then 1 else 0 := by
  rw [mode_pair, ← wave_orthogonal hR hm hn hi hj]
  apply integral_congr_ae
  filter_upwards [(mode_embed hR m n).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem R.compact.measurableSet] with p hp hp'
  rw [hp, indicator_of_mem hp']

theorem mode_complete (hR : Regular 4 R) (v : H R)
    (h : ∀ m n : ℕ, 0 < m → 0 < n → ⟪embed R v, embed R (mode hR m n)⟫ = 0) :
    v = 0 := by
  have hi := integrableOn_Lp_of_measure_ne_top (embed R v) (by norm_num)
    R.compact.measure_lt_top.ne
  have hz := wave_complete hR hi (fun m n hm hn => (mode_pair hR v m n).symm.trans (h m n hm hn))
  have hv : ∀ᵐ p ∂volume, p ∉ interior R.pts → embed R v p = 0 :=
    Strict.vanish (K:=R) (z:=Capacity.Dirichlet.realize R v.val) v.property
  have he : embed R v = 0 := by
    apply Lp.ext
    filter_upwards [hv, (ae_restrict_iff' R.compact.measurableSet).mp hz, Lp.coeFn_zero ℝ 2
      (volume : Measure Plane)] with p hp hz' hp'
    rw [hp']
    by_cases h' : p ∈ R.pts
    · exact hz' h'
    exact hp (fun hin => h' (interior_subset hin))
  apply Subtype.ext
  apply Capacity.Dirichlet.inclusion_injective R
  change embed R v = embed R 0
  exact he.trans (embed R).toLinearMap.map_zero.symm

end Polygon.Square.Domain
