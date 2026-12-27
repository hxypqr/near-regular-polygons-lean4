import Polygon.OrbitWordParamConeJetSupportsSymbol

/-! # The actual residual, multiplied by compact adjacent masks -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}

variable {X Y : Set Plane} {V : Bool → Set Rays} {T d a : ℝ} {W : Slab}

lemma guarded_mul {f g m : SceneDomain N → ℂ} {u : SceneDomain N}
    (hs : ContDiffAt ℝ ∞ (siteScene i) u) (hz : u.1 ∈ ball (0:space N) a)
    (hi : Inside (siteScene i u))
    (hm : ∀ v, m v ≠ 0 → v.2.1 ∈ X ∧ v.2.2 ∈ Y)
    (he : ∀ v ∈ supportBox i X Y a, f v = g v) :
    m * f =ᶠ[𝓝 u] m * g := by
  filter_upwards [continuousAt_fst.eventually (isOpen_ball.mem_nhds hz),
    hs.continuousAt.eventually (inside_open hi)] with v hv hv'
  by_cases h : m v = 0
  · simp only [Pi.mul_apply,h,zero_mul]
  exact congrArg (m v * ·) (he v ⟨⟨ball_subset_closedBall hv,hm v h⟩,hv'⟩)

lemma guarded_zero {f m : SceneDomain N → ℂ} {u : SceneDomain N}
    (hs : ContDiffAt ℝ ∞ (siteScene i) u) (hz : u.1 ∈ ball (0:space N) a)
    (hi : Inside (siteScene i u))
    (hm : ∀ v, m v ≠ 0 → v.2.1 ∈ X ∧ v.2.2 ∈ Y)
    (ho : u ∉ closure (supportBox i X Y a)) :
    m * f =ᶠ[𝓝 u] fun _ => 0 := by
  filter_upwards [continuousAt_fst.eventually (isOpen_ball.mem_nhds hz),
    hs.continuousAt.eventually (inside_open hi),isClosed_closure.isOpen_compl.mem_nhds ho]
    with v hv hv' hv''
  have h : m v = 0 := by
    by_contra h
    exact hv'' (subset_closure ⟨⟨ball_subset_closedBall hv,hm v h⟩,hv'⟩)
  rw [Pi.mul_apply,h,zero_mul]

lemma guarded_regular {m f : SceneDomain N → ℂ} {u : SceneDomain N}
    {R : ℝ → SceneDomain N → ℂ} {k j : ℕ} {M q : ℝ}
    (hs : ContDiffAt ℝ ∞ (siteScene i) u) (hz : u.1 ∈ ball (0:space N) a)
    (hi : Inside (siteScene i u))
    (hm : ∀ v, m v ≠ 0 → v.2.1 ∈ X ∧ v.2.2 ∈ Y)
    (he : ∀ v ∈ supportBox i X Y a, f v = Jet.scaled R k q v)
    (hf : ∀ v ∈ closure (supportBox i X Y a),
      ContDiffAt ℝ ∞ (Jet.scaled (fun q v => m v * R q v) k q) v)
    (hM : 0 ≤ M) (hb : ∀ v ∈ closure (supportBox i X Y a),
      |q|^(k+1) * ‖iteratedFDeriv ℝ j (Jet.scaled (fun q v => m v * R q v) k q) v‖ ≤ M) :
    ContDiffAt ℝ ∞ (m * f) u ∧
      |q|^(k+1) * ‖iteratedFDeriv ℝ j (m * f) u‖ ≤ M := by
  by_cases hu : u ∈ closure (supportBox i X Y a)
  · have h' : m * f =ᶠ[𝓝 u] Jet.scaled (fun q v => m v * R q v) k q := by
      filter_upwards [guarded_mul hs hz hi hm he] with v hv
      rw [hv]
      simp only [Pi.mul_apply,Jet.scaled,Pi.smul_apply,smul_eq_mul]
      exact mul_left_comm _ _ _
    refine ⟨(hf u hu).congr_of_eventuallyEq h',?_⟩
    rw [(h'.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
    exact hb u hu
  have heq := guarded_zero (f:=f) hs hz hi hm hu
  refine ⟨(contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq heq,?_⟩
  rw [(heq.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,ContinuousMultilinearMap.opNorm_zero,mul_zero]
  exact hM

theorem supportBox_estimate (hn : 3 ≤ N) (hX : IsCompact X) (hY : IsCompact Y)
    (hv : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo)
    (he : ∀ᶠ z in 𝓝 (0:space N), ∀ x ∈ X, ∀ y ∈ Y,
      ∀ b, readings i x y z b ∈ V b)
    {m : SceneDomain N → ℂ} (hc : ContDiff ℝ ∞ m)
    (hm : ∀ v, m v ≠ 0 → v.2.1 ∈ X ∧ v.2.2 ∈ Y) :
    ∃ (a : ℝ) (A : ℕ → SceneDomain N → ℂ),
      0 < a ∧ (∀ k, Jet.Uniform (closure (supportBox i X Y a)) (fun _ => A k)) ∧
      (∀ u ∈ supportBox i X Y a, A 0 u = vertexLead W i u) ∧
      ∀ k j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
        Tail.Fan.NormalData K z → ∀ x ∈ interior K.pts, ∀ y ∈ interior K.pts,
        ∀ h p t : ℝ, p/h ≠ 0 →
          ContDiffAt ℝ ∞ (m * wallError W i A k h p t) (z,x,y) ∧
          |p/h|^(k+1) * ‖iteratedFDeriv ℝ j (m * wallError W i A k h p t) (z,x,y)‖ ≤ M := by
  obtain ⟨a,A,R,ha,hA,hR,h₀,hr⟩ := supportBox_symbol hn hX hY hv hw he
  refine ⟨a,A,ha,hA,h₀,fun k j => ?_⟩
  have hm' : Jet.Uniform (closure (supportBox i X Y a)) (fun _ => m) :=
    Jet.fixed (F:=m) (supportBox_compact (i:=i) (a:=a) hX hY) (fun _ _ => hc.contDiffAt)
  have hu : Jet.Uniform (closure (supportBox i X Y a)) (fun q v => m v * R k q v) := hm'.mul (hR k)
  obtain ⟨M,hM,hb⟩ := hu.scaled_bound k j
  refine ⟨M,hM,?_⟩
  filter_upwards [ball_mem_nhds (0:space N) ha,siteScene_smooth hn i] with z hz hs
  intro K G x hx y hy h p t hq
  have hi : Inside (siteScene i (z,x,y)) := siteScene_inside G hx hy

  exact guarded_regular (i:=i) (X:=X) (Y:=Y) (a:=a) (M:=M) (f:=wallError W i A k h p t) (m:=m) (R:=R k) (u:=(z,x,y))
    (k:=k) (j:=j) (q:=p/h) (hs x y) hz hi hm
    (fun v hv => hr k v hv h p t hq)
    (fun v hv => hu.scaled_smooth k (p/h) hv) hM (hb (p/h))

end Polygon.Transfer.NormalForm.Sectors
