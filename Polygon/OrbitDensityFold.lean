import Polygon.OrbitDensityAgree
import Polygon.OrbitUnfoldGate
import Polygon.OrbitRouteTangency

/-! # Even extension across moving straight walls -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Unfold
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
open Coherent.Moving Metric
variable (F : Mobile Y Z)
variable {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin N)}
    {K : Body} {r : ℝ}

lemma reflection_smooth (hn : 3 ≤ N) (i : Fin N) (y : Plane) :
    ∀ᶠ q in 𝓝 ((0:space N),y), ContDiffAt ℝ ∞
      (fun a : space N × Plane => reflectSide i a.1 a.2) q := by
  have hs : ContDiff ℝ ∞ (fun a : space N × Plane => movedSide i a.1) := by
    simp_rw [movedSide_eq]
    exact contDiff_const.add ((OrbitMark.delta i).contDiff.comp contDiff_fst)
  have hp : ContDiff ℝ ∞ (fun a : space N × Plane => point i a.1) :=
    contDiff_const.add ((read i).contDiff.comp contDiff_fst)
  have hd : ‖movedSide i 0‖^2 ≠ 0 := by rw [movedSide_zero,side_unit hn];norm_num
  filter_upwards [((hs.norm_sq ℝ).continuous.continuousAt (x:=(0,y))).eventually_ne hd] with q hq
  have hv := contDiff_snd.sub hp
  have he := (contDiff_const (c := (2:ℝ))).mul (hs.inner ℝ hv)
  exact (hp.contDiffAt.add ((he.contDiffAt.div (hs.norm_sq ℝ).contDiffAt hq).smul
    hs.contDiffAt)).sub hv.contDiffAt

def folded (j : Fin Y.A.count) (a : Option (Fin N)) (q : space N × Plane) :=
  (F.G.m q.1 j).f (foldSite q.1 q.2 a)

lemma folded_eq {x y : Plane} {i : Fin N}
    (hc : diskChart 0 K x r (some i)) (hy : y ∈ ball x r)
    (he : Shear.Billiard.face 0 i y = 1) (j : Fin Y.A.count) :
    ∀ᶠ q in 𝓝 ((0:space N),y), folded F j (some i) q = (F.G.m q.1 j).f q.2 := by
  obtain ⟨_,_,_,hu⟩ := hc
  obtain ⟨h₁,h₂,_,h₃⟩ := hu y hy
  have hf : y ∈ frontier K.pts :=
    ⟨subset_closure (h₁.mpr he.le),fun h => (h₂.mp h).ne he⟩
  have ha := ((continuousAt_snd (p := ((0:space N),y))).dist
    ((reflection_smooth hn i y).self_of_nhds.continuousAt))
  have hh : dist y (reflectSide i 0 y) < F.G.radius := by
    rw [(h₃ hf).2,dist_self]
    exact F.G.pos
  filter_upwards [ha.eventually (eventually_lt_nhds hh),
    (continuous_fst.tendsto ((0:space N),y)).eventually F.G.even] with q hq hz
  rw [folded,foldSite]
  split
  · rfl
  exact hz i q.2 hq.le j

lemma folded_smooth {x y : Plane} {a : Option (Fin N)}
    (hc : diskChart 0 K x r a) (hy : y ∈ ball x r) (j : Fin Y.A.count) :
    ∀ᶠ q in 𝓝 ((0:space N),y), ContDiffAt ℝ ∞ (folded F j a) q := by
  cases a with
  | none => exact Eventually.of_forall fun _ => (F.G.smooth j).contDiffAt
  | some i =>
    have hf := Shear.Billiard.face_continuous hn i y
    rcases lt_trichotomy (Shear.Billiard.face 0 i y) 1 with h|h|h
    · filter_upwards [(hf.eventually (eventually_lt_nhds h)).eventually_nhds] with q hq
      refine (F.G.smooth j).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hq] with p hp
      rw [folded,foldSite,if_pos hp.le]
    · filter_upwards [(folded_eq F hc hy h j).eventually_nhds] with q hq
      exact (F.G.smooth j).contDiffAt.congr_of_eventuallyEq hq
    · filter_upwards [(hf.eventually (eventually_gt_nhds h)).eventually_nhds,
        reflection_smooth hn i y] with q hq hr
      refine (((F.G.smooth j).contDiffAt).comp q (contDiffAt_fst.prodMk hr)).congr_of_eventuallyEq ?_
      filter_upwards [hq] with p hp
      rw [folded,foldSite,if_neg hp.not_ge]
      rfl

theorem gate_smooth (hc : ∀ i, diskChart 0 K (X i) r (m i)) (w : Y.SlotWord S)
    (v : CycleSpace S.degree) (hv : ∀ i, v.1 i ∈ ball (X i) r) :
    ∀ᶠ q in 𝓝 ((0:ℝ),(0:space N),v), ContDiffAt ℝ ∞
      (fun p : Mobile.AmbientPhase N S.degree => gate F w m p.2.1 p.2.2.1) q := by
  let f := fun (i : Fin (S.degree+1)) (p : Mobile.AmbientPhase N S.degree) =>
    (p.2.1,p.2.2.1 i)
  have hf (i) : ContDiff ℝ ∞ (f i) := by unfold f;fun_prop
  have hu (i) := ((hf i).continuous.tendsto (0,0,v)).eventually
    (folded_smooth F (hc i) (hv i) (w i))
  filter_upwards [eventually_all.mpr hu] with q hq
  unfold gate
  apply contDiffAt_prod
  intro i _
  exact (hq i).comp q (hf i).contDiffAt

lemma gate_real (w : Y.SlotWord S) (m : Fin (S.degree+1) → Option (Fin N))
    (z : space N) (y : Fin (S.degree+1) → Plane) :
    ((gate F w m z y).re:ℂ) = gate F w m z y := by
  choose u _ hu using fun i => F.G.values z (w i) (foldSite z (y i) (m i))
  simp only [gate,hu,← Complex.ofReal_prod,Complex.ofReal_re]

end Unfold
end Polygon.Transfer.NormalForm.Sectors
