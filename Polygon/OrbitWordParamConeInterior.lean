import Polygon.OrbitWordParamConeTaper

/-! # A common interior taper for the ray integrals on a family of strict cuts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan Tail.Fan.OrientedHull OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {n m : ℕ} [NeZero n] {R : Body} (D : Circuit n (m+1))

/-- Entry is checked on one positive sample on each of the two rays at each
reference vertex. The samples are taken in the actual polygon. -/
theorem inward_of_entry (hn : 3 ≤ n) (hR : Regular n R)
    (hi : ∀ i, ∃ t : ℝ, 0 < t ∧ point (D.legs i).start 0 +
      t • incoming (D.legs (i-1)) ∈ interior (body hn hR 0).pts)
    (ho : ∀ i, ∃ t : ℝ, 0 < t ∧ point (D.legs i).start 0 +
      t • outgoing (D.legs i) ∈ interior (body hn hR 0).pts) : inward D := by
  have h := (oriented_hulls hn).self_of_nhds
  intro i j hj
  have he : line (displaced (0:space n)) j (point (D.legs i).start 0) = 1 := by
    have he : point (D.legs i).start 0 = displaced 0 (wall D i+1) := by
      rw [wall,sub_add_cancel]
      rfl
    rw [he]
    rcases hj with rfl|rfl
    · exact (h.ends _).2
    exact (h.ends _).1
  have hl (v : Plane) (hv : ∃ t : ℝ, 0 < t ∧
      point (D.legs i).start 0 + t • v ∈ interior (body hn hR 0).pts) :
      line (displaced (0:space n)) j v < 0 := by
    obtain ⟨t,ht,hv⟩ := hv
    rw [show (body hn hR 0).pts = convexHull ℝ (Set.range (displaced (0:space n))) from
      (body_actual hn hR).self_of_nhds,h.interior_iff] at hv
    have hh := hv j
    rw [map_add,he,map_smul,smul_eq_mul] at hh
    by_contra! hv'
    linarith only [hh,mul_nonneg ht.le hv']
  exact ⟨hl _ (hi i),hl _ (ho i)⟩

/-- The zero-order support restriction needed for the physical kernel
identification follows from a single spatial localization, uniformly
over the arc and every reference cut of the plan. -/
theorem tapered_integral (hn : 3 ≤ n) (hR : Regular n R) (hd : inward D)
    {C : Cutoff} {x : space n} (Y : Cone.Plan D C x) :
    ∃ b : V m → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ᶠ u in 𝓝 0, b u = 1) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s, Y.supports s →
        ∀ p, ∀ F : Cone.Anchored D (h • t • x) s p, ∀ a : V m → ℂ,
          (∫ u in F.g '' F.U, (b u * a u) * Cone.mix D
            (chartPulse D (h • t • x) Y.P.gates (Cone.duration D s) h
              (frequency p u) (atSite D ((h • t • x,u),s)))) =
            Cone.siteIntegral D (h • t • x) Y.P.gates F (fun u => b u * a u) h := by
  obtain ⟨b,hb,hk,he,hu⟩ := taper D hn hd (show 0 < 2*Y.a from mul_pos two_pos Y.P.positive)
  refine ⟨b,hb,hk,he,?_⟩
  filter_upwards [Cone.along_arc x hu,Cone.along_arc x (normal_data hn hR)]
    with h hf hg t ht s hs p F a
  refine integral_eq D (hg t ht) _ F (fun u => b u * a u) h ?_
  intro u hu
  exact hf t ht s ⟨fun j => (hs j).1.1,fun j => by linarith only [(hs j).2.1]⟩ u
    (left_ne_zero_of_mul hu)

end Polygon.Transfer.NormalForm.Sectors
