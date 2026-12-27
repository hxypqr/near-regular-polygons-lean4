import Polygon.OrbitActualOpenSeries

/-! Smoothness on a neighborhood of the limiting physical configurations,
simultaneously in scale, polygon displacement, sites and frequencies. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open CornerPlan Metric
open scoped Classical ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h ρ d : ℝ} {K : Body}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}
variable {i : Fin (S.degree+1)} {p : ℝ} {x y : Plane}



theorem iso_open (hn : 3 ≤ N) (x y : Plane) (l : List (Fin N)) :
    ∀ᶠ v in 𝓝 ((0:space N),x,y),
      ContDiffAt ℝ ∞ (fun q : SceneDomain N => Shear.Path.iso q.1 l q.2.2) v := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => contDiffAt_snd.snd
  | cons i w ih =>
    have hs : ContDiff ℝ ∞ (fun q : SceneDomain N => movedSide i q.1) := by
      simp_rw [movedSide_eq]
      exact contDiff_const.add ((OrbitMark.delta i).contDiff.comp contDiff_fst)
    have hp : ContDiff ℝ ∞ (fun q : SceneDomain N => point i q.1) :=
      contDiff_const.add ((read i).contDiff.comp contDiff_fst)
    have hd : ‖movedSide i 0‖^2 ≠ 0 := by rw [movedSide_zero,side_unit hn];norm_num
    filter_upwards [ih, ((hs.norm_sq ℝ).continuous.tendsto ((0:space N),x,y)).eventually
      (eventually_ne_nhds hd)] with v hi hne
    have hv := hi.sub hp.contDiffAt
    have hq := (contDiffAt_const (c := (2:ℝ))).mul (hs.contDiffAt.inner ℝ hv)
    exact (hp.contDiffAt.add ((hq.div (hs.contDiffAt.norm_sq ℝ) hne).smul hs.contDiffAt)).sub hv

theorem trail_open (hn : 3 ≤ N) {j : Fin N} {e : Bool} {n : ℤ}
    (ht : 0 < trail j 0 x y e n) :
    ∀ᶠ v in 𝓝 ((0:space N),x,y),
      ContDiffAt ℝ ∞ (fun q : SceneDomain N => trail j q.1 q.2.1 q.2.2 e n) v := by
  filter_upwards [iso_open hn x y (imageWord j e n).reverse,
    (trail_smooth hn ht).continuousAt.eventually (eventually_gt_nhds ht)] with v hi hv
  change 0 < trail j v.1 v.2.1 v.2.2 e n at hv
  simp only [trail,dist_eq_norm] at hv ⊢
  exact (hi.sub contDiffAt_snd.fst).norm ℝ (norm_pos_iff.mp hv)

lemma VertexSeries.extended_regular (V : Y.VertexSeries Z S w i) (k : ℕ) (h : ℝ)
    (hp : 0 < p) {v : SceneDomain N} (hv : ∀ j, ContDiffAt ℝ ∞ (V.A j) v) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × SceneDomain N => V.extended k q.1 q.2.1 q.2.2)
      (h,p,v) := by
  have hp' : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × SceneDomain N =>
      Complex.I * (q.1:ℂ) / (q.2.1:ℂ)) (h,p,v) :=
    by
      simp only [div_eq_mul_inv]
      exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        contDiffAt_fst)).mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
          contDiffAt_snd.fst).inv hp')
  unfold extended
  apply ContDiffAt.sum
  intro j _
  exact (hq.pow _).mul ((hv j).comp _ contDiffAt_snd.snd)

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (J : Finset (Fin (S.degree+1))) (V : Y.SeriesBundle Z S w J)
    (l : Fin (S.degree+1) → Beam.Image) {i : Fin (S.degree+1)}


lemma extendedFactor_open (h : ℝ) (hp : 0 < p)
    (hx : Y.ClosedSite Z S w J V l 0 i x y) (ho : ∀ i hi, (V i hi).OpenTable) :
    ∀ᶠ u in 𝓝 (h,p,(0:space N),x,y), ∀ k, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × SceneDomain N =>
      Y.extendedFactor Z S w J V l k q.2.2.1 q.1 i q.2.2.2.1 q.2.2.2.2 q.2.1) u := by
  have hu : ∀ᶠ u in 𝓝 (h,p,(0:space N),x,y), 0 < u.2.1 :=
    (continuous_snd.fst.tendsto _).eventually (eventually_gt_nhds hp)
  have hv : Tendsto (fun q : ℝ × ℝ × SceneDomain N => q.2.2)
      (𝓝 (h,p,0,x,y)) (𝓝 (0,x,y)) := continuous_snd.snd.tendsto _
  by_cases hi : i ∈ J
  · simp only [ClosedSite,dif_pos hi] at hx
    simp only [extendedFactor,dif_pos hi]
    filter_upwards [hu,hv.eventually (trail_open hn ((half_pos P.pos).trans_le hx))]
      with u hu ht k
    let T := fun q : ℝ × ℝ × SceneDomain N =>
      (q.1,trail (Y.A.edge (w i)) q.2.2.1 q.2.2.2.1 q.2.2.2.2 (l i).1 (l i).2,q.2.1)
    have htr := ContDiffAt.comp u
      (f:=fun q : ℝ × ℝ × SceneDomain N => q.2.2)
      (g:=fun v : SceneDomain N =>
        trail (Y.A.edge (w i)) v.1 v.2.1 v.2.2 (l i).1 (l i).2) ht contDiffAt_snd.snd
    have ht' : ContDiffAt ℝ ∞ T u :=
      contDiffAt_fst.prodMk (htr.prodMk contDiffAt_snd.fst)
    exact contDiffAt_const.mul (((Y.slotApertures Z S i).extension_smooth
      (half_pos P.pos) (T u) hu).comp _ (f:=T) ht')
  simp only [ClosedSite,dif_neg hi] at hx
  simp only [extendedFactor,dif_neg hi]
  filter_upwards [hu,hv.eventually (ho i hi _ hx)] with u hu ht k
  exact (V i hi).extended_regular k u.1 hu ht

lemma extendedProduct_open (h : ℝ) {v : CycleSpace S.degree} (hp : ∀ i, 0 < v.2 i)
    (hx : ∀ i, Y.ClosedSite Z S w J V l 0 i (v.1 (previous i)) (v.1 i))
    (ho : ∀ i hi, (V i hi).OpenTable) :
    ∀ᶠ u in 𝓝 (h,(0:space N),v), ∀ k, ContDiffAt ℝ ∞ (fun q : ℝ × space N × CycleSpace S.degree =>
      Y.extendedProduct Z S w J V l k q.2.1 q.1 q.2.2) u := by
  let T := fun (i : Fin (S.degree+1)) (q : ℝ × space N × CycleSpace S.degree) =>
    (q.1,q.2.2.2 i,q.2.1,q.2.2.1 (previous i),q.2.2.1 i)
  have ht (i) : ContDiff ℝ ∞ (T i) := by unfold T;fun_prop
  have he := eventually_all.mpr fun i =>
    ((ht i).continuous.tendsto (h,0,v)).eventually
      (Y.extendedFactor_open Z S w J V l h (hp i) (hx i) ho)
  filter_upwards [he] with u hu k
  unfold extendedProduct
  apply contDiffAt_prod
  intro i _
  exact (hu i k).comp u (f:=T i) (ht i).contDiffAt

end Polygon.Transfer.NormalForm.Sectors.Mesh
