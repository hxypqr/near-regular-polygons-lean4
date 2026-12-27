import Polygon.Secants
import Polygon.ShapeRate

/-! Quantified inputs for Sections 2–9. A chart is data to be constructed,
not a typeclass or an axiom asserting that such data exist. -/
noncomputable section
open Filter Topology
namespace Polygon

def loss (Q : Body → Body) (K : Body) : ℝ := eigen K 0 - eigen (Q K) 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Atlas (n : ℕ) (R : Body) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : Body → E
  Q : Body → Body
  polygon : ∀ K, NGon n (Q K)
  encloses : ∀ K, K.pts ⊆ (Q K).pts
  close : ∀ {K}, Approaches K R → Approaches (Q ∘ K) R
  center : ∀ {P}, (∀ i, NGon n (P i)) → Approaches P R →
    Tendsto (fun i => p (P i)) atTop (𝓝 0)
  /-- Complete clusters up to an increasing family of reference gaps. -/
  m : ℕ → ℕ
  cofinal : Tendsto m atTop atTop
  F : ℕ → ℝ → E → ℝ
  A : ℕ → ℝ → E →L[ℝ] ℝ
  a : ℝ → E →L[ℝ] ℝ
  factor : ∀ H t, 0 < t → ∃ r > 0, ∀ P, NGon n P → gap P R < r →
    firstHeat P t (m H) = F H t (p P)
  smooth : ∀ H t, 0 < t → HasStrictFDerivAt (F H t) (A H t) 0
  jetLimit : ∀ t, 0 < t → ∀ v, Tendsto (fun H => A H t v) atTop (𝓝 (a t v))
  arcs : ∀ v, ShapeRate.Realization (fun t => a t v)

structure Chart (n : ℕ) (R : Body) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    extends Atlas n R E where
  span : Submodule.span ℝ (a '' Set.Ioi 0) = ⊤

/-- Spectral estimates needed independently of the choice of coordinates. -/
structure SpectrumFacts : Prop where
  nonneg : ∀ K j, 0 ≤ eigen K j
  domain : ∀ {P K : Body}, P.pts ⊆ K.pts → ∀ j, eigen K j ≤ eigen P j
  strict : ∀ {P K : Body}, P.pts ⊆ K.pts → eigen K 0 = eigen P 0 → K.pts = P.pts

namespace Chart
variable {n : ℕ} {R : Body} (D : Chart n R E)

theorem tiny (v : E) : Four.Expansion (fun t => D.a t v) :=
  ShapeRate.expansion_of_arcs (D.arcs v)

def cost (P K : Body) : ℝ := loss D.Q K + ‖D.p (D.Q K) - D.p P‖

theorem loss_nonneg (S : SpectrumFacts) (K) : 0 ≤ loss D.Q K :=
  sub_nonneg.mpr (S.domain (D.encloses K) 0)

/-- Main missing convex-cut input. The limits here use only Q(K) and K,
never a second polygon P. In the zero-cut case c and g may be zero. -/
def CutLimits : Prop :=
  ∀ K : ℕ → Body, Approaches K R →
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ → ℝ) (g : ℝ → ℝ), StrictMono φ ∧
    (∀ H t, 0 < t →
      Tendsto (fun i => (firstHeat (D.Q (K (φ i))) t (D.m H) -
        firstHeat (K (φ i)) t (D.m H)) / loss D.Q (K (φ i))) atTop (𝓝 (c H t))) ∧
    (∀ t, 0 < t → Tendsto (fun H => c H t) atTop (𝓝 (g t))) ∧
    ((∀ i, loss D.Q (K (φ i)) = 0) ∨ Four.Detection g)

theorem separates {v : E} (hv : ∀ t, 0 < t → D.a t v = 0) : v = 0 := by
  by_contra hv0
  obtain ⟨L, hL1, hL⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv0)
  have hm : L ∈ Submodule.span ℝ (D.a '' Set.Ioi 0) := by
    rw [D.span]; exact Submodule.mem_top
  have h : L v = 0 := by
    clear hL hL1
    induction hm using Submodule.span_induction with
    | mem f hf => obtain ⟨t, ht, rfl⟩ := hf; exact hv t ht
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  exact hv0 (norm_eq_zero.mp (hL.symm.trans h))

theorem first_limit {P K : ℕ → Body} (hP : ∀ i, NGon n (P i))
    (hp : Approaches P R) (hk : Approaches K R)
    {B : ℕ → ℝ} {v : E} (hB : ∀ i, 0 < B i)
    (hbound : ∀ i, ‖D.p (D.Q (K i)) - D.p (P i)‖ ≤ B i)
    (hv : Tendsto (fun i => (B i)⁻¹ • (D.p (D.Q (K i)) - D.p (P i))) atTop (𝓝 v))
    (H : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => (firstHeat (D.Q (K i)) t (D.m H) - firstHeat (P i) t (D.m H)) /
      B i) atTop (𝓝 (D.A H t v)) := by
  have hq := D.close hk
  have lim := secant (D.smooth H t ht)
    (D.center (fun i => D.polygon (K i)) hq) (D.center hP hp) hB hbound hv
  obtain ⟨r, hr, he⟩ := D.factor H t ht
  unfold Approaches at hp hq
  apply lim.congr'
  filter_upwards [hp.eventually (gt_mem_nhds hr), hq.eventually (gt_mem_nhds hr)] with i hi hj
  rw [he _ (D.polygon (K i)) hj, he _ (hP i) hi]

end Chart
end Polygon
