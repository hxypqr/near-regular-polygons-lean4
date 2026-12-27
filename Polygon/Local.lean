import Polygon.Chart
import Polygon.ClusterBody

/-! Passage from complete clusters to a finite initial spectrum.
No estimate is obtained by discarding an absolute heat-trace tail. -/
noncomputable section
namespace Polygon.Chart
open Filter Topology
variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (D : Chart n R E) (S : SpectrumFacts)
include S

theorem rescale (K : Body) (t B : ℝ) (m : ℕ) :
    (loss D.Q K / B) * ((firstHeat (D.Q K) t m - firstHeat K t m) / loss D.Q K) =
      (firstHeat (D.Q K) t m - firstHeat K t m) / B := by
  by_cases hz : loss D.Q K = 0
  · have h := S.strict (D.encloses K) (sub_eq_zero.mp hz).symm
    have : D.Q K = K := by
      cases he : D.Q K
      rw [he] at h
      cases K
      simp_all only
    rw [this, sub_self, zero_div, mul_zero, zero_div]
  · field_simp

/-- Assembling the two successive extractions. The limit is taken in the
sequence first, and through reference spectral gaps second. -/
theorem exclude (cuts : D.CutLimits)
    {P K : ℕ → Body} (hP : ∀ i, NGon n (P i))
    (hp : Approaches P R) (hk : Approaches K R)
    {B : ℕ → ℝ} (hB : ∀ i, 0 < B i)
    (hbound : ∀ i, ‖D.p (D.Q (K i)) - D.p (P i)‖ ≤ B i)
    {v : E} {β : ℝ} (hβ : 0 ≤ β) (hunit : β + ‖v‖ = 1)
    (hv : Tendsto (fun i => (B i)⁻¹ • (D.p (D.Q (K i)) - D.p (P i))) atTop (𝓝 v))
    (hb : Tendsto (fun i => loss D.Q (K i) / B i) atTop (𝓝 β))
    (herr : ∀ j, Tendsto (fun i => (eigen (P i) j - eigen (K i) j) / B i) atTop (𝓝 0)) :
    False := by
  obtain ⟨φ, c, g, hφ, hc, hg, hdet⟩ := cuts K hk
  have hf (t : ℝ) (ht : 0 < t) (H : ℕ) : D.A H t v = β * c H t := by
    have l := D.first_limit hP hp hk hB hbound hv H ht
    have small := Clusters.prefix_small (P := P) (K := K) hB
      (fun i => S.nonneg (P i)) (fun i => S.nonneg (K i)) herr (D.m H) ht
    have l' := (l.add small).comp hφ.tendsto_atTop
    rw [add_zero] at l'
    have r := (hb.comp hφ.tendsto_atTop).mul (hc H t ht)
    refine tendsto_nhds_unique l' (r.congr' ?_)
    filter_upwards with i
    simp only [Function.comp_apply, D.rescale S]
    ring
  have eq (t) (ht : 0 < t) : D.a t v = β * g t := by
    refine tendsto_nhds_unique (D.jetLimit t ht v) (((hg t ht).const_mul β).congr' ?_)
    exact Eventually.of_forall fun H => (hf t ht H).symm
  have pos : 0 < β := by
    refine lt_of_le_of_ne hβ ?_
    intro hz
    have hzero := D.separates (v := v) (fun t ht => by rw [eq t ht, ← hz, zero_mul])
    simp [hzero, ← hz] at hunit
  rcases hdet with hzero | hd
  · have h := hb.comp hφ.tendsto_atTop
    have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 β) := by
      apply h.congr'
      filter_upwards with i
      simp [hzero]
    exact pos.ne (tendsto_nhds_unique tendsto_const_nhds hz)
  · exact Four.impossible pos eq (D.tiny v) hd

variable [FiniteDimensional ℝ E]

theorem finite_local (cuts : D.CutLimits) :
    ∃ (r C : ℝ) (J : ℕ), 0 < r ∧ 0 < C ∧ 0 < J ∧
      ∀ P K, NGon n P → gap P R < r → gap K R < r →
      ∀ δ, 0 ≤ δ → Matches P K J δ → D.cost P K ≤ C * δ := by
  by_contra h
  obtain ⟨P, K, hP, hp, hk, hB, herr⟩ := bad_sequence (B := D.cost) h
  let z := fun i => D.p (D.Q (K i)) - D.p (P i)
  obtain ⟨φ, v, β, hφ, hβ, hunit, hv, hb⟩ :=
    normalize (z := z) (fun i => D.loss_nonneg S (K i)) hB (fun _ => rfl)
  exact D.exclude S cuts (P := P ∘ φ) (K := K ∘ φ) (fun i => hP (φ i))
    (hp.subseq hφ) (hk.subseq hφ) (B := fun i => D.cost (P (φ i)) (K (φ i)))
    (fun i => hB (φ i)) (fun i => le_add_of_nonneg_left (D.loss_nonneg S _))
    hβ hunit hv hb (fun j => (herr j).comp hφ.tendsto_atTop)

end Polygon.Chart
