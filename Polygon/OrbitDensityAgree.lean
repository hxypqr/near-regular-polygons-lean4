import Polygon.OrbitDensityTube

/-! # Exact agreement of the localized and original amplitudes -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh.Center
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
variable (c : Y.Center)
open Mobile Metric

def Enclosed (g : c.Gate) (d : ℝ) :=
  ∀ᶠ z in 𝓝 (0:space N), ∀ y, g z y ≠ 0 → c.Touch y ∧ ∀ i, y i ∈ ball (c.V i) d

lemma Enclosed.follows {c : Y.Center} {g : c.Gate} {d : ℝ}
    (h : c.Enclosed g d) : c.Follows g := fun y hy => (h.self_of_nhds y hy).1

lemma patch_mem (hp : c.p = 1) {δ d : ℝ} (hd : 0 < d) (hδ : δ ≤ d)
    (hb : Mesh.InBand C D δ) (v : CycleSpace c.S.degree)
    (hf : slotFrequency c.S C D v.2 ≠ 0)
    (ht : c.Touch v.1) (hx : ∀ i, v.1 i ∈ ball (c.V i) d) : v ∈ c.patch d := by
  refine ⟨?_,ht⟩
  rw [mem_closedBall,Prod.dist_eq,max_le_iff,hp]
  refine ⟨(dist_pi_le_iff hd.le).mpr fun i => (mem_ball.mp (hx i)).le,?_⟩
  refine (dist_pi_le_iff hd.le).mpr fun i => le_trans ?_ hδ
  have he := Finset.prod_ne_zero_iff.mp hf i (Finset.mem_univ _)
  apply (hb (c.S.label i) (v.2 i) ?_).le
  exact left_ne_zero_of_mul (Complex.ofReal_ne_zero.mp he)

lemma agree (hp : c.p = 1) {δ d : ℝ} (hd : 0 < d) (hδ : δ ≤ d)
    (hb : Mesh.InBand C D δ) {g : c.Gate} (hg : c.Enclosed g d)
    {b : c.Field → ℝ}
    (hf : ∀ᶠ t in 𝓝 ((0:ℝ),(0:space N)), ∀ v ∈ c.patch d, b (t.1,t.2,v) = 1)
    (V : Y.SeriesBundle Z c.S c.w c.J) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ k v,
      c.sectionSymbol x V C D k g b (h,s) v =
        g (h • s • x) v.1 * Y.freeInterpolation c.S c.w c.J V c.l C D k (h,h • s • x,v) := by
  filter_upwards [scaled_path x hf,Cone.along_arc x hg] with h hh hu s hs k v
  simp only [sectionSymbol,raw,weighted,freeInterpolation]
  by_cases he : g (h • s • x) v.1 = 0
  · simp [he]
  by_cases hm : slotFrequency c.S C D v.2 = 0
  · simp [hm]
  obtain ⟨ht,hx⟩ := hu s hs _ he
  have hv : b (h,h • s • x,v) = 1 := hh s hs v (c.patch_mem hp hd hδ hb v hm ht hx)
  rw [hv,Complex.ofReal_one,one_mul]

end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors
