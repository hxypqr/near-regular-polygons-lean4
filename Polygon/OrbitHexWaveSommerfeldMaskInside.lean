import Polygon.OrbitHexWaveSommerfeldMaskWall
import Polygon.OrbitHexWaveSommerfeldMaskEnvelopeJets
import Polygon.OrbitSpatialCoherentBall

/-! A rejected packet either contributes zero or its whole closed
disk is interior. This gives the true zero extension at the packet scale. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Profile
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Hexagon.Packet Hexagon.Packet.Spectral
open Annulus Shear.Billiard.Angular CutOrder
open scoped ContDiff InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N] {A : Layout N} {z : space N} {e : Fin N}
    {B a : ℝ} {D : ℕ → ℝ} {u : FilterMask} {K : Body} {h : ℝ}
    (G : Profile) (c ξ : Plane)

def interiorEnvelope (h : ℝ) (f u : FilterMask) (K : Body) : Plane → ℂ :=
  {y : Plane | c+√h • y ∈ interior K.pts}.indicator (fun y => conj (G.envelope c h f u y))

lemma envelope_active (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count)
    (hne : G.interiorEnvelope c h (A.m j) u K ≠ 0) :
    ∃ p ∈ A.supports j, p ∈ interior K.pts ∧ Outside z e B a p ∧ dist p c ≤ √h := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hne
  have hp : c+√h • y ∈ interior K.pts := by
    by_contra hx
    exact hy (Set.indicator_of_notMem (s:={w : Plane | c+√h • w ∈ interior K.pts}) hx _)
  have he : G.envelope c h (A.m j) u y ≠ 0 := by
    intro he
    exact hy (by simp [interiorEnvelope,hp,he])
  obtain ⟨hb,hm,ho⟩ := G.envelope_support c hg H j he
  refine ⟨_,hm,hp,ho,?_⟩
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_right (sqrt_nonneg _) hb.le

lemma interiorEnvelope_eq (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (f u : FilterMask) (hi : ∀ y ∈ disk, c+√h • y ∈ interior K.pts) :
    G.interiorEnvelope c h f u K = (fun y => conj (G.envelope c h f u y)) := by
  funext y
  by_cases hx : c+√h • y ∈ interior K.pts
  · simp [interiorEnvelope,hx]
  have hg' : G.g y = 0 := by
    by_contra hy
    exact hx (hi y (Metric.ball_subset_closedBall (hg hy)))
  simp [interiorEnvelope,envelope,hg']

end Polygon.Transfer.NormalForm.Sectors.Coherent.Profile

namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open Shear.Billiard Shear.Billiard.Angular Metric
open scoped ContDiff
variable {z : space N} {K : Body} {a B h : ℝ} {u : FilterMask}

open Coherent

theorem Shielded.active_disk (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (m : ℕ) :
    ∃ r R : ℝ, 0 < r ∧ ∀ᶠ v in 𝓝 (0:space N) ×ˢ 𝓝[>] (0:ℝ),
    let z := v.1
    let h := v.2
    ∀ {K : Body}, Tail.Fan.NormalData K z → NearTable z K →
    Y.A.Valid K (displaced z) P.radius →
    (Y.A.supports (w (previous i)) ∩ interior K.pts).Nonempty →
    (Y.A.supports (w i) ∩ interior K.pts).Nonempty →
    ∀ {B : ℝ} {D : ℕ → ℝ} {u : FilterMask}, 0 ≤ B →
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) D u →
    ∀ j ∈ ({w (previous i),w i} : Set (Fin Y.A.count)),
    ∀ F : Coherent.Profile, Function.support F.g ⊆ ball 0 1 →
    ∀ c : Plane, F.interiorEnvelope c h (Y.A.m j) u K ≠ 0 →
      dist c (point (Y.A.edge (w i)+1) z) ∈ Icc r R ∧
      ∀ y ∈ disk, c+√h • y ∈ interior K.pts := by
  obtain ⟨t,ht,hv⟩ := H.clearance hz
  obtain ⟨r,R,hr,he⟩ := H.annular
  refine ⟨r/2,R+r,half_pos hr,?_⟩
  have h₁ : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h < 1 :=
    (show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))
  filter_upwards [((hv.and he).prod_mk ((Coherent.clearance m (lt_min ht hr)).and h₁))] with v ht'
  rcases v with ⟨z,h⟩
  obtain ⟨⟨hv',he'⟩,hc,hh,hu⟩ := ht'
  dsimp only
  change 0 < h at hh
  change h < 1 at hu
  intro K G T V hx hy B D u hB Hs j hj F hf c hne
  have hα : 0 ≤ angleExponent m := by
    unfold angleExponent
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  let a := h^angleExponent m
  have ha : a ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hh _,Real.rpow_le_one hh.le hu.le hα⟩
  obtain ⟨p,hp,hp',ho,hd⟩ := F.envelope_active c hf Hs j hne
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨y,hy,hy'⟩ := hy
  let q := point (Y.A.edge (w i)+1) z
  have he₀ : dist p q ∈ Icc r R ∧ ball p (t*a/8) ⊆ interior K.pts := by
    rcases hj with rfl|rfl
    · exact ⟨he' p hp y hy p (by simp),
        hv' G T V p hp hp' y hy hy' p (by simp) B a hB ha ho⟩
    exact ⟨he' x hx p hp p (by simp),
      hv' G T V x hx hx' p hp hp' p (by simp) B a hB ha ho⟩
  have ht₀ : min t r * a ≤ t*a := mul_le_mul_of_nonneg_right (min_le_left ..) ha.1.le
  have hr₀ : min t r * a ≤ r :=
    (mul_le_of_le_one_right (le_min ht.le hr.le) ha.2).trans (min_le_right ..)
  change √h ≤ min t r * a / 512 at hc
  rw [dist_comm] at hd
  constructor
  · change dist c q ∈ Icc (r/2) (R+r)
    constructor <;> linarith [he₀.1.1,he₀.1.2,dist_triangle c p q,dist_triangle p c q,dist_comm p c]
  intro v hvs
  apply he₀.2
  have hb : dist (c+√h • v) c ≤ √h := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (by simpa [disk] using hvs)
  rw [mem_ball]
  linarith [dist_triangle (c+√h • v) c p,mul_pos ht ha.1]

end Polygon.Transfer.NormalForm.Sectors.Mesh

