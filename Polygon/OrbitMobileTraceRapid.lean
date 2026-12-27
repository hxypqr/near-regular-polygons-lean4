import Polygon.OrbitMobileTraceShort

/-! # Rapid decay under a fixed coarse separation

Moving gates are bounded by a single integrable indicator, regardless
of their derivatives. One rapid factor absorbs the polynomial bounds
for every other member of the cycle. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h r : ℝ}
variable (F : Mobile Y Z)

open scoped Classical
variable {n : ℕ} {a : ℝ} {W : Slab} {U : Bool → Set Cone.Rays}

lemma majorant :
    ∃ g : Plane → ℝ, Integrable g ∧ (∀ y, 0 ≤ g y) ∧
      ∀ z, F.Ready z → ∀ (i : Fin Y.A.count) y, ‖(F.G.m z i).f y‖ ≤ g y := by
  let E := ⋃ i, Y.A.supports i
  have he : IsCompact E := isCompact_iUnion fun i => Y.fine.smooth.support i
  refine ⟨E.indicator (fun _ => (1:ℝ)),
    (integrable_indicator_iff he.measurableSet).mpr (integrableOn_const he.measure_lt_top.ne),
    fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y,?_⟩
  intro z hz i y
  by_cases hy : y ∈ E
  · obtain ⟨v,hv,hf⟩ := F.G.values z i y
    rw [Set.indicator_of_mem hy,hf,Complex.norm_real,Real.norm_of_nonneg hv.1]
    exact hv.2
  have hs : y ∉ tsupport (F.G.m z i).f := fun h => hy (mem_iUnion.mpr ⟨i,hz.support i h⟩)
  rw [Set.indicator_of_notMem hy,image_eq_zero_of_notMem_tsupport hs,norm_zero]

variable {g : Plane → ℝ}
    (hg : ∀ z, F.Ready z → ∀ (i : Fin Y.A.count) y, ‖(F.G.m z i).f y‖ ≤ g y)

include hg in
theorem kernel_control (W : Slab) (hc : Away C) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : space N), F.Ready z → Y.A.safe z a →
      ∀ (K : Body) (h t : ℝ), 0 < h → h ≤ 1 →
      ∀ (w : Fin (n+1) → Fin Y.A.count) (i : Fin (n+1)),
      Link g ((F.G.layout z).prior w i) ((F.G.layout z).supports (w i))
        ((F.G.layout z).kernel K z W C h t (w i)) (M/h^2) := by
  obtain ⟨B,hB,hb⟩ := Region.waveKernel_cost W hc ha
  refine ⟨B,hB,fun z hz hw K h t hh hu w i => ?_⟩
  apply Region.link (by positivity) (hg z hz (w i))
  intro x _ y _
  exact hb _ (hw (w i)).1 (hw (w i)).2 _ x y h t hh hu

include hg in
theorem kernel_rapid (hc : Away C) (H : W.Rapid U)
    (w : Fin (n+1) → Fin Y.A.count) (i : Fin (n+1)) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, F.Ready z → Y.A.safe z a → Y.A.separated z w i U →
      ∀ (K : Body) (h t : ℝ), 0 < h →
      Link g ((F.G.layout z).prior w i) ((F.G.layout z).supports (w i))
        ((F.G.layout z).kernel K z W C h t (w i)) (B*h^k) := by
  obtain ⟨B,hB,hb⟩ := Region.waveKernel_rapid hc H k
  refine ⟨B,hB,fun z hz hw he K h t hh => ?_⟩
  apply Region.link (by positivity) (hg z hz (w i))
  intro x hx y hy
  exact hb _ (hw (w i)).1 _ x y (F.separated hz he x hx y hy) h t hh

private lemma enlarge {s u : Set Plane} {J : SpatialKernel} {a b : ℝ}
    (hp : ∀ y, 0 ≤ g y) (h : Link g s u J a) (hle : a ≤ b) : Link g s u J b :=
  ⟨h.nonneg.trans hle,h.vanishes,fun x hx y => (h.bound x hx y).trans
    (mul_le_mul_of_nonneg_right hle (hp y))⟩

/-- One miss of a coarse single-step word gives a rapid trace estimate
for the same word on the moving mesh. -/
theorem miss_rate (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (hd : Away D)
    (x : space N) (q : ℝ) (w : Y.Word) (hm : Y.miss w) :
    Rate q (fun h s => F.value b C D x h s w) := by
  obtain ⟨i,U,hU,he⟩ := hm
  obtain ⟨g,hi,hp,hg⟩ := F.majorant
  obtain ⟨a,ha,hsafe⟩ := Y.A.safe_near hn hR
  obtain ⟨j,hj⟩ := exists_nat_gt q
  obtain ⟨M,hM,hmc⟩ := F.kernel_control (n:=P.n) hg Y.W hc ha
  obtain ⟨N',hN,hmd⟩ := F.kernel_control (n:=P.n) hg Y.W hd ha
  obtain ⟨A,hA,hac⟩ := F.kernel_rapid (a:=a) hg hc hU w i (j+2*P.n)
  obtain ⟨B,hB,had⟩ := F.kernel_rapid (a:=a) hg hd hU w i (j+2*P.n)
  apply Rate.lower _ hj.le
  refine ⟨(A+B)*(M+N')^P.n*(∫ y, g y)^(P.n+1),?_⟩
  filter_upwards [F.value_integral b hc hd x,along_arc x he,along_arc x hsafe,
    self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with h ht hu hx hh hl s hs
  change 0 < h at hh
  obtain ⟨hz,ht'⟩ := ht s hs
  rw [ht' w,Real.rpow_natCast]
  let z := h • s • x
  let K := body hn hR z
  let T := F.G.layout z
  change ‖loop (T.kernel K z Y.W D h P.t) (T.kernel K z Y.W C h P.t) P.n w‖ ≤ _
  apply loop_rapid_bound (S:=T.supports) hi hp w i hh j (M+N') (A+B)
  · obtain ⟨J,hJ,hj⟩ := T.step K z Y.W C D h P.t w i
    rw [hj,add_mul]
    rcases hJ with rfl|rfl
    · exact enlarge hp (hac z hz (hx s hs) (hu s hs) K h P.t hh)
        (le_add_of_nonneg_right (by positivity))
    exact enlarge hp (had z hz (hx s hs) (hu s hs) K h P.t hh)
      (le_add_of_nonneg_left (by positivity))
  intro l _
  obtain ⟨J,hJ,hj⟩ := T.step K z Y.W C D h P.t w l
  rw [hj,add_div]
  rcases hJ with rfl|rfl
  · exact enlarge hp (hmc z hz (hx s hs) K h P.t hh hl.le w l)
      (le_add_of_nonneg_right (by positivity))
  exact enlarge hp (hmd z hz (hx s hs) K h P.t hh hl.le w l)
    (le_add_of_nonneg_left (by positivity))

/-- The same uniform estimate after merging two neighboring time steps. -/
theorem slot_rapid (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (hd : Away D)
    (x : space N) (q : ℝ) {S : Window.Schedule (P.n+1)} (w : Y.SlotWord S)
    (H : Y.slotMiss Z S w) :
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc hd h S w)) := by
  obtain ⟨i,U,hU,he⟩ := H
  obtain ⟨g,hi,hp,hg⟩ := F.majorant
  obtain ⟨a,ha,hsafe⟩ := Y.A.safe_near hn hR
  obtain ⟨j,hj⟩ := exists_nat_gt q
  choose m hm hcost using fun l => F.kernel_control (n:=S.degree) hg
    ((S.label l).aperture Y.W Z) ((S.label l).bandpass_away hc hd) ha
  obtain ⟨B,_,hb⟩ := F.kernel_rapid (a:=a) hg ((S.label i).bandpass_away hc hd) hU w i
    (j+2*S.degree)
  apply Rate.lower _ hj.le
  refine ⟨B*(∑ l, m l)^S.degree*(∫ y, g y)^(S.degree+1),?_⟩
  filter_upwards [along_arc x F.ready,along_arc x (normal_data hn hR),along_arc x he,
    along_arc x hsafe,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h hv ho hu hx hh hl s hs
  change 0 < h at hh
  have hz := hv s hs
  let z := h • s • x
  let K := body hn hR z
  rw [F.product_trace b hz (ho s hs) hc hd hh,Real.rpow_natCast]
  apply loop_rapid_bound (S:=fun a : Y.Tag => (F.G.layout z).supports a.2)
    hi hp (labeled S.label w) i hh j (∑ l, m l) B
  · rw [Mesh.self_step]
    exact hb z hz (hx s hs) (hu s hs) K h ((S.label i).instant P.t) hh
  intro l _
  rw [Mesh.self_step]
  exact enlarge hp (hcost l z hz (hx s hs) K h ((S.label l).instant P.t) hh hl.le w l)
    (div_le_div_of_nonneg_right (Finset.single_le_sum (f:=m) (fun l _ => hm l)
      (Finset.mem_univ l)) (sq_nonneg h))

end Polygon.Transfer.NormalForm.Sectors.Mobile
