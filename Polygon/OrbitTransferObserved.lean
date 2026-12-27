import Polygon.TailHeight
import Polygon.OrbitTransferTaylor

/-! A spectral test supported below one gap has projected jet in the
heat span, provided that the true heat tails decay faster than all the
frequencies below this gap. -/
noncomputable section
namespace Polygon
namespace Transfer
open Wave Real Filter Topology Finset Module Asymptotics
open scoped ContDiff

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] {n : ℕ}

def LinearMotion (m : ℕ) (roots : ℕ → E → ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ i < m, ∀ x, (fun t : ℝ => roots i (t • x) - e i) =O[𝓝[>] 0] fun t => t

def pieces (n : ℕ) (roots : ℕ → E → ℝ) (e : ℕ → ℝ) (i j : ℕ) (x : E) :=
  extract n (fun t => (roots i (t • x) - e i)^j)

def moments (n m : ℕ) (roots : ℕ → E → ℝ) (e : ℕ → ℝ)
    (L : Dual ℝ (E → ℝ)) (b : ℝ) (j : ℕ) :=
  ∑ i ∈ range m with e i = b, L (pieces n roots e i j)

variable {m : ℕ} {roots : ℕ → E → ℝ} {e : ℕ → ℝ}

theorem observed (L : Dual ℝ (E → ℝ)) (hm : LinearMotion m roots e)
    {F : E → ℝ} (hs : ContDiffAt ℝ (n:ℕ) F 0)
    {φ : ℝ → ℝ} (hφ : ∀ i < m, ContDiffAt ℝ (n:ℕ) φ (e i))
    (he : ∀ᶠ x in 𝓝 (0:E), F x = ∑ i ∈ range m, φ (roots i x)) :
    L (jet n F) = ∑ b ∈ (range m).image e, ∑ j ∈ range (n+1),
      coeff φ b j * moments n m roots e L b j := by
  have hj : jet n F = ∑ i ∈ range m, ∑ j ∈ range (n+1),
      coeff φ (e i) j • pieces n roots e i j := by
    funext x
    rw [along hs x]
    have hh : (F ∘ line x) =ᶠ[𝓝[>] 0] ∑ i ∈ range m, (φ ∘ roots i ∘ line x) := by
      have ht : Tendsto (line x) (𝓝[>] 0) (𝓝 0) :=
        ((line x).continuous.tendsto' _ _ (map_zero _)).mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually he] with t ht'
      simp only [Finset.sum_apply,Function.comp_apply,ht']
    have hc := extract_eq (n := n) (f := F ∘ line x)
      (g := ∑ i ∈ range m, (φ ∘ roots i ∘ line x))
      ((isLittleO_zero _ _).congr' (hh.mono fun t ht => (sub_eq_zero.mpr ht).symm) EventuallyEq.rfl)
    rw [hc,map_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro i hi
    rw [Finset.sum_apply]
    exact evaluate (hφ i (mem_range.mp hi)) (hm i (mem_range.mp hi) x)
  rw [hj,map_sum,← sum_fiberwise_of_maps_to
    (show ∀ i ∈ range m, e i ∈ (range m).image e from fun _ hi => mem_image_of_mem _ hi)]
  apply sum_congr rfl
  intro b _
  simp only [moments,mul_sum]
  rw [sum_comm (s := range (n+1))]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2,map_sum]
  simp only [map_smul,smul_eq_mul]

end Transfer

namespace Transfer
open Real Filter Topology Finset Module Asymptotics Metric Set OrbitMark OrbitFactor

variable {n : ℕ} [NeZero n] {R : Body}

lemma mark_bound (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ x in 𝓝 (0 : space n), gap (body hn hR x) R ≤ (marking hn hR).bound * ‖x‖ := by
  let A := marking hn hR
  have he : A.hull 0 = R.pts := by
    rw [hR.2,Orbit.Marking.hull]
    have hz : A.vertices 0 = vertex n := by
      funext i
      rw [Orbit.Marking.vertices,map_zero,add_zero]
    rw [hz]
  filter_upwards [body_actual hn hR] with x hx
  have h : gap (body hn hR x) R ≤ hausdorffDist (body hn hR x).pts R.pts := by
    simpa only [show ⇑(IsometryEquiv.refl Plane) = id from rfl, Set.image_id] using
      gap_le (body hn hR x) R (IsometryEquiv.refl Plane)
  rw [hx,← he] at h
  simpa only [sub_zero] using h.trans (A.hull_bound x 0)

private lemma deviation {a u v : ℝ} (ha : 1/2 < a) (hb : a < 1) (hv : 0 ≤ v)
    (h : a^2 * v ≤ u ∧ u ≤ v / a^2) : |u - v| ≤ 8 * v * (1-a) := by
  have h₁ : 1 - a^2 ≤ 2*(1-a) := by nlinarith [sq_nonneg (1-a)]
  have h₂ : 1 - a^2 ≤ 8*(1-a)*a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le)
      (show 0 ≤ a^2 - 1/4 by nlinarith)]
  rw [abs_le]
  constructor
  · nlinarith [h.1,mul_le_mul_of_nonneg_right h₁ hv,
      mul_nonneg hv (sub_nonneg.mpr hb.le)]
  · apply (sub_le_iff_le_add).mpr
    exact h.2.trans ((div_le_iff₀ (by nlinarith : 0 < a^2)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right h₂ hv]))

theorem motion (hn : 3 ≤ n) (hR : Regular n R) (m : ℕ) :
    LinearMotion m (fun j x => eigen (body hn hR x) j) (eigen R) := by
  intro j _ x
  obtain ⟨c,hc⟩ := R.inside
  obtain ⟨b,hb,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hc)
  let r := b/2
  have hr : 0 < r := half_pos hb
  have hi : closedBall c (2*r) ⊆ R.pts := by rw [show 2*r = b by dsimp [r]; ring]; exact hball
  let C := ((marking hn hR).bound * ‖x‖ + 1) / r
  have ha : Tendsto (fun t : ℝ => 1 - C*t) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul C).const_sub 1
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).smul_const x
  refine isBigO_iff.mpr ⟨8 * eigen R j * C,?_⟩
  filter_upwards [ha.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    ht.eventually (mark_bound hn hR),self_mem_nhdsWithin] with t ha' hg hp
  change 0 < t at hp
  rw [norm_smul,Real.norm_of_nonneg hp.le] at hg
  have hd : gap (body hn hR (t • x)) R < (1-(1-C*t))*r := by
    rw [sub_sub_cancel]
    unfold C
    rw [mul_right_comm,div_mul_cancel₀ _ hr.ne']
    linarith
  have hb' : 1-C*t < 1 := by
    have hpos := lt_of_le_of_lt (gap_nonneg _ _) hd
    exact sub_pos.mp (pos_of_mul_pos_left hpos hr.le)
  have hm := Selection.two_sides scaled_inclusion hr (by linarith : 0 < 1-C*t) hb' hi hd j
  have hl := (first_positive R).le.trans (eigen_ordered R (Nat.zero_le j))
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hp.le]
  exact (deviation ha' hb' hl hm).trans_eq (by ring)

end Transfer
end Polygon
