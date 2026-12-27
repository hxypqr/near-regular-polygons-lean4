import Polygon.OrbitBandPorts

/-! # Independent period shifts of the angular parameters

The identity acts on the diffraction weights only. Length differentials
are always evaluated at the actual shifted parameters.
-/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real Wave OrbitMark OrbitMark.Closing
variable {n : ℕ} {x y u v : ℝ}

def Lift (n : ℕ) (x u : ℝ) := ∃ j : ℤ, x = u + j * (2*M n)

lemma Lift.refl (n : ℕ) (u : ℝ) : Lift n u u := ⟨0,by simp⟩

lemma Lift.add (h : Lift n x u) (t : ℝ) : Lift n (x+t) (u+t) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j,by rw [h]; ring⟩

lemma Lift.weight_right (h₅ : 5 ≤ n) (h : Lift n y v) (A x : ℝ) :
    Pole.weight (beta n) A x y = Pole.weight (beta n) A x v := by
  obtain ⟨j,rfl⟩ := h
  have hp : Function.Periodic (Pole.weight (beta n) A x) (2*M n) :=
    fun t => Pole.weight_period (beta_spec h₅).1 A x t
  simpa only [zsmul_eq_mul] using hp.zsmul j v

lemma Lift.weight (h₅ : 5 ≤ n) (h : Lift n x u) (g : Lift n y v) (A : ℝ) :
    Pole.weight (beta n) A x y = Pole.weight (beta n) A u v := by
  rw [g.weight_right h₅,Pole.weight_symm,h.weight_right h₅,Pole.weight_symm]

lemma Lift.factor (h₅ : 5 ≤ n) (h : Lift n x u) (g : Lift n y v) (c : Contact) :
    Contact.factor n x y c = Contact.factor n u v c := by
  cases c with
  | absent => rfl
  | opposite => exact h.weight h₅ g _
  | same =>
    simp only [Contact.factor,← Pole.translated (beta_spec h₅).1]
    exact (h.add _).weight h₅ g _

end Polygon.Transfer.Shear.Order

