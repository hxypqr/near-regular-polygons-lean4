import Polygon.BridgeEdgeNormal

/-! # The estimates on a common side strip, including the limiting normal density -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Contact Tangential Set Filter Topology Metric Real Clusters OrbitMark
open scoped ContDiff RealInnerProductSpace
attribute [local instance] Capacity.Dirichlet.separable

variable {n : ℕ} [NeZero n] {R A : Body} {K P : ℕ → Body}
    {a b d L r : ℝ} {F : Frames n R K} {i : Fin n} {M : LimitModes R}

lemma panels (hn : 3 ≤ n) (hR : Regular n R) (S : Setting A R (Q hn hR ∘ K) K)
    (C : Converging S.family M)
    (he : ∀ᶠ k in atTop, (placed R (Q hn hR ∘ K) K k).pts =
      Contact.region (fun i => F.v i k) (fun i => ⟪F.v i k,F.c i k⟫))
    (i : Fin n) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ (U : ℕ → Plane → ℝ) (d L : ℝ), 0 < d ∧ 1 ≤ L ∧
      (∀ᶠ k in atTop, Panel (C.u k 0) (U k) (F.c i k) (F.v i k) a b d L) := by
  obtain ⟨ρ,hρ,hf⟩ := flat_eventually hn hR F he i ha hab hb
  obtain ⟨D,hD⟩ := (Selection.spectral_continuity scaled_inclusion
    (Q_close hn hR S.near_inner) 0).bddAbove_range
  have h (k : ℕ) : Strict.Helm.Mode (S.family.outer k) (C.u k 0) (C.L 0) D :=
    ⟨C.lip k 0,_,_,S.family.weakMode_mem k 0,S.family.weakMode_weak k 0,
      C.ae k 0,(eigen_pos _ _).le,hD (mem_range_self k)⟩
  choose! U hU using fun k (hk : Flat (S.family.outer k) (F.c i k) (F.v i k) a b ρ) =>
    panel hk hab.le hρ (h k)
  let L := cost (C.L 0) D ρ
  refine ⟨U,ρ/4,max L 1,by positivity,le_max_right ..,?_⟩
  filter_upwards [hf] with k hk
  have H := hU k hk
  exact ⟨H.smooth,H.unit,H.value,H.zero,H.nearby,
    fun _ hx _ hy => (H.first _ hx _ hy).trans (le_max_left ..),fun _ hw _ _ =>
    (H.second _ hw _ _).trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)⟩

lemma grad {S : Family A R P K} (hn : 3 ≤ n) (hR : Regular n R) (C : Converging S M)
    (F : Frames n R K) (i : Fin n) (ha : 0 < a) (hb : b < 1) (hi : Icc a b ⊆ ball edge r)
    {U : ℕ → Plane → ℝ} (hl : 1 ≤ L) (hd : 0 < d)
    (hp : ∀ᶠ k in atTop, Panel (C.u k 0) (U k) (F.c i k) (F.v i k) (edge-r) (edge+r) d L) :
    Gradients (fun _ => 1) (fun k => part (U k) (F.c i k) (F.v i k) (turn (F.v i k)))
      (fun k => part (U k) (F.c i k) (F.v i k) (-F.v i k))
      (fun x => groundWeight n R (fold x)) a b := by
  have hm {x : ℝ} (h : x ∈ ball edge r) : x ∈ Icc (edge-r) (edge+r) := by
    rw [mem_ball,Real.dist_eq,abs_lt] at h
    constructor <;> linarith [h.1,h.2]
  have hs {x : ℝ} (hx : x ∈ Icc a b) : x ∈ Icc (edge-r) (edge+r) := hm (hi hx)
  have hL := zero_lt_one.trans_le hl
  constructor
  · exact hp.mono fun k H => ⟨part_cont H.smooth _ _ _,part_cont H.smooth _ _ _⟩
  · filter_upwards [hp] with k H x hx
    have hz : (fun t => pull (U k) (F.c i k) (F.v i k) t 0) =ᶠ[𝓝 x] fun _ => 0 :=
      (isOpen_ball.eventually_mem (hi hx)).mono fun _ h => H.zero _ (hm h)
    exact (partials H.smooth _ _ x 0).1.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hz)
  · apply normal_uniform hn hR F C i ha hb hL.le hd
    filter_upwards [hp] with k H
    exact ⟨H.smooth,H.unit,fun _ h => H.value _ (hs h),fun _ h => H.zero _ (hs h),
      fun _ h => H.nearby _ (hs h),fun _ h => H.first _ (hs h),H.second⟩
  refine ⟨d,L,hd,hL,?_⟩
  filter_upwards [hp] with k H
  exact ⟨by simpa using hl,fun _ hx => ⟨H.vert hL.le (turn_one H.unit) (hs hx),
    H.vert hL.le (by rw [norm_neg,H.unit]) (hs hx)⟩⟩

end SideKernel.Edge
end Polygon
