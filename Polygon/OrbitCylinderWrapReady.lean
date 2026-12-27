import Polygon.OrbitCylinderWrapAdvance

/-! # Two incident edges suffice even at a collapsed port -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray
open scoped Classical
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F : Room}
    {s u v x y z : ℝ} {i : Fin n} {R : Plane → Plane → Prop}

theorem ready (hn : 5 ≤ n) (hs : switch s) (hF : Has n j a F)
    (hi : F.locate 0 u = point i 0) (hu : |u| = half n j a)
    (hb : turns a m = b) (hz : z = v-u+s*m*pitch n j)
    (hr : m = 0 ∨ -s*v < half n j (!b)) (x y : ℝ) :
    ∃ (d : Bool) (G : Room) (w : ℝ) (l : ℕ), Has n j d G ∧
      G.locate 0 w = point i 0 ∧ |w| = half n j d ∧
      Launched n j a F i x y (G.speed x y) ∧ turns d l = b ∧
      z = v-w+s*l*pitch n j ∧
      (l ≠ 0 → s*w < half n j d ∧ -s*v < half n j (!b)) := by
  by_cases h : m = 0 ∨ s*u < half n j a
  · exact ⟨a,F,u,m,hF,hi,hu,.inl rfl,hb,hz,fun h₀ => ⟨h.resolve_left h₀,hr.resolve_left h₀⟩⟩
  push Not at h
  obtain _|m := m
  · exact (h.1 rfl).elim
  have hr' := hr.resolve_left h.1
  obtain ⟨G,k,w,hG,hk,hg,hi',hw,hw',hb',hz'⟩ :=
    advance hn hs hF hi (switch_eq hs hu.le (not_lt.mpr h.2)).1 hb hz
  by_cases hh : m = 0 ∨ s*w < half n j (!a)
  · exact ⟨!a,G,w,m,hG,hi',hw,.inr ⟨k,s,hs,hk,.inl (hg x y).symm⟩,hb',hz',
      fun h₀ => ⟨hh.resolve_left h₀,hr'⟩⟩
  push Not at hh
  obtain _|m := m
  · exact (hh.1 rfl).elim
  obtain ⟨J,l,t,hJ,hl,hj,hp,ht,ht',hb'',hz''⟩ :=
    advance hn hs hG hi' (switch_eq hs hw.le (not_lt.mpr hh.2)).1 hb' hz'
  refine ⟨_,J,t,m,hJ,hp,ht,
    .inr ⟨k,s,hs,hk,.inr ⟨G,l,hG,hg,hl,(hj x y).symm⟩⟩,hb'',hz'',fun _ => ⟨?_,hr'⟩⟩
  have hpos := pitch_pos hn hF.positive
  rw [pitch,← half_sum n j a] at hpos
  rw [ht',Bool.not_not]
  linarith [hh.2]

end Polygon.Transfer.Shear.Axis.Strips.Wrap
