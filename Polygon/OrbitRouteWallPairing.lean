import Polygon.OrbitRouteWallSmooth

/-! # Removal of a physical integration boundary by an odd test -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Wall
open Real Set MeasureTheory Metric OrbitMark Tail.Fan Cone Hexagon.Packet.Spectral

theorem odd_integral {E : Set Plane} (hE : MeasurableSet E)
    (R : Plane ≃ᵢ Plane) (hR : Function.Involutive R)
    {F A g : Plane → ℂ} (he : EqOn F A E)
    (ho : ∀ x, F (R x) = -F x)
    (hc : ∀ x, g x ≠ 0 → ((x ∈ E ∧ R x ∉ E) ∨ (x ∉ E ∧ R x ∈ E) ∨ R x = x))
    (hi : Integrable (fun x => F x * g x)) :
    (∫ x, F x * g x) = ∫ x in E, A x * (g x - g (R x)) := by
  classical
  let f := fun x => F x * g x
  let a := E.indicator f
  let b := E.indicator (fun x => F x * g (R x))
  have hh : f = a - b ∘ R := by
    funext x
    simp only [f,a,b,Pi.sub_apply,Function.comp_apply]
    rw [Set.indicator_apply,Set.indicator_apply]
    simp only [hR x]
    by_cases hg : g x = 0
    · simp [hg]
    rcases hc x hg with ⟨hx,hr⟩|⟨hx,hr⟩|hx
    · simp [hx,hr]
    · simp [hx,hr,ho]
    have h₀ := ho x
    rw [hx] at h₀
    have hz : F x = 0 := by linear_combination (1/2) * h₀
    simp [hx,hz]
  have ha : Integrable a := hi.indicator hE
  have hb' : Integrable (b ∘ R) := by
    rw [show b ∘ R = a - f by rw [hh];abel]
    exact ha.sub hi
  have hb : Integrable b :=
    ((Region.preserving R).integrable_comp_emb R.toHomeomorph.measurableEmbedding).mp hb'
  have hi' := (Region.preserving R).integral_comp R.toHomeomorph.measurableEmbedding b
  calc
    _ = ∫ x, (a - b ∘ R) x := by rw [←hh]
    _ = ∫ x, (a - b) x := by
      simp only [Pi.sub_apply]
      rw [integral_sub ha hb',integral_sub ha hb]
      exact congrArg ((∫ x, a x) - ·) hi'
    _ = ∫ x in E, A x * (g x - g (R x)) := by
      rw [← integral_indicator hE]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ E
      · simp only [a,b,f,Pi.sub_apply,indicator_of_mem hx,he hx,mul_sub]
      simp [a,b,hx]

variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n} {x y : Plane}
    {W : Slab} {e f : Bool} {h p t : ℝ} {g : Plane → ℂ}

def Covered (z : space n) (K : Body) (i : Fin n) (e : Bool) (g : Plane → ℂ) :=
  ∀ x, g x ≠ 0 →
    ((x ∈ interior K.pts ∧ mirror z i e x ∉ interior K.pts) ∨
     (x ∉ interior K.pts ∧ mirror z i e x ∈ interior K.pts) ∨ mirror z i e x = x)

theorem odd_left (G : Tail.Fan.NormalData K z) (hy : y ∈ interior K.pts)
    (hc : Covered z K i e g)
    (hi : Integrable (fun x => full W z i e f x y h p t * g x)) :
    (∫ x, full W z i e f x y h p t * g x) =
      ∫ x in interior K.pts, wallKernel W i z x y h p t * (g x - g (mirror z i e x)) :=
  odd_integral (F:=fun x => full W z i e f x y h p t)
    (A:=fun x => wallKernel W i z x y h p t) isOpen_interior.measurableSet _
    (mirror_involutive z i e) (fun _ hx => full_eq G hx hy W i e f h p t)
    (fun x => full_left G i W e f x y h p t) hc hi

theorem odd_right (G : Tail.Fan.NormalData K z) (hx : x ∈ interior K.pts)
    (hc : Covered z K i f g)
    (hi : Integrable (fun y => full W z i e f x y h p t * g y)) :
    (∫ y, full W z i e f x y h p t * g y) =
      ∫ y in interior K.pts, wallKernel W i z x y h p t * (g y - g (mirror z i f y)) :=
  odd_integral (F:=fun y => full W z i e f x y h p t)
    (A:=fun y => wallKernel W i z x y h p t) isOpen_interior.measurableSet _
    (mirror_involutive z i f) (fun _ hy => full_eq G hx hy W i e f h p t)
    (fun y => full_right G i W e f x y h p t) hc hi

end Polygon.Transfer.NormalForm.Sectors.Wall
