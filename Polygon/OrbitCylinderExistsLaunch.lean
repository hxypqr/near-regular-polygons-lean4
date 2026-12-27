import Polygon.OrbitCylinderActualSeed
import Polygon.OrbitCylinderForward

/-! # Constructing actual trajectories with the selected lengths and bearings -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Axis Billiard
variable {n a b : ℕ} [NeZero n] {K : Body} {c : Bool}

theorem Projected.interior (hn : 5 ≤ n) (hK : Regular n K) {r u : ℝ}
    (h : Projected n K u r) (hu : u ∈ Set.Ioo 0 (wedge n)) :
    ∃ M : Leg n, Trajectory K M 0 ∧ M.length 0 = r ∧ bearing M = u := by
  have hw := hu.1.trans hu.2
  have he : u ∈ Set.Icc (0:ℝ) (wedge n) := ⟨hu.1.le,hu.2.le⟩
  rcases h with ⟨_,h|h⟩|⟨M,hm,hl,hr⟩
  · exact False.elim (hu.1.ne' (h.unique hw he ⟨le_rfl,hw.le⟩))
  · exact False.elim (hu.2.ne (h.unique hw he ⟨hw.le,le_rfl⟩))
  · refine ⟨M,hm,hl,(hr.unique hw he ?_).symm⟩
    rw [wedge,mul_div_assoc]
    exact ⟨InnerProductGeometry.angle_nonneg ..,by linarith [bearing_upper hn hK hm]⟩

theorem CutTable.generate (H : CutTable n K) (hn : 5 ≤ n) (hK : Regular n K)
    (ha : 0 < a) (hb : 0 < b) {l : ℝ} (hl : 0 < l)
    (hs : l^2 = X n c b ^ 2 + outerY n c a b ^ 2) :
    ∃ M : Leg n, Trajectory K M 0 ∧ M.length 0 = l ∧
      bearing M = departure n c (shiftAngle n c a b) := by
  let j : ℤ := if c then 1 else 0
  let i : ℤ := if c then 2 else -1
  have hi : i*(π/n) = tilt n c := by cases c <;> norm_num [i,tilt,Twist.angle]
  have he (t : ℝ) : atWall n j c t = departure n c t := by
    cases c <;> simp [j,atWall,oriented,departure]
  have h : Projected n K (atWall n j c 0) (q n c) := by
    have hh : atWall n j c 0 = initial n c := by
      rw [he];cases c <;> simp [departure,initial,Twist.angle]
    rw [hh]
    exact start_ray hn hK c
  obtain ⟨v,r,hv,hr⟩ := H.inclined_down h (2*n*b) i
  obtain ⟨w,p,hw,hp⟩ := H.up hr (2*n*a)
  rw [hi,scale_turns] at hv
  rw [scale_turns] at hw
  obtain ⟨h₁,h₂⟩ := Across.forward hn ha hb hl hs hv hw
  rw [h₁,h₂,he] at hp
  exact hp.interior hn hK (fit_range hn (shiftAngle_range hn ha hb c) c).1

theorem Label.exists_launch {A : Piece n → Prop} (L : Label n A)
    (H : CutTable n K) (hn : 5 ≤ n) (hK : Regular n K) (ha : 0 < a) :
    ∃ M : Leg n, Trajectory K M 0 ∧ M.length 0 = L.len a ∧
      bearing M = bearing (L.leg a) := by
  have hu : bearing (L.leg a) = departure n L.chord (L.angleAt a) :=
    ((L.fits a ha).angles hn ha L.positive L.winding).1
  rw [hu]
  exact H.generate hn hK ha L.positive (L.root hn a).1 ((L.fits a ha).square hn L.winding)

end Polygon.Transfer.Shear

