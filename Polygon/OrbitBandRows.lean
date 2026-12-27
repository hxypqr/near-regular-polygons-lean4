import Polygon.OrbitBandAdmissible
import Polygon.OrbitBandForm
import Polygon.OrbitShearMoment

/-! # Simultaneous continuation of angular weights and length variations -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Filter Topology Set Module OrbitMark OrbitMark.Closing
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}

namespace Order
variable (O : Order n r (Fin m)) (F : Fin m → Label n A)

def SmoothAngles (p : Fin m → ℝ) := ∀ i, sin (p i) ≠ 0

theorem avoids_sine :
    Avoids (fun p => SmoothAngles (angles (m := m) p)) m := by
  apply Avoids.all (good := fun i : Fin m => fun p => sin (p i.val) ≠ 0)
  intro i
  apply Avoids.nonzero
  intro j hj p t ht
  exact Real.analyticAt_sin.comp (Separate.coord i.val m j hj p t ht)

omit [NeZero r] in
theorem clear_covector {p : ℕ → ℝ} (hp : SmoothAngles (angles (m := m) p)) (j : ℕ) :
    ClearAt (p j) (fun t x => O.covector F (angles (Function.update p j t)) x) := by
  simp only [covector_apply,angles]
  apply ClearAt.sum Finset.univ (f := fun i t x => (F i).form
    (Function.update p j t i.val) (action n (O.symm i)⁻¹ x))
  intro i _
  by_cases h : i.val = j
  · subst j
    simp only [Function.update_self]
    exact ((F i).clear_form (hp i)).comp (action n (O.symm i)⁻¹)
  · simp only [Function.update_of_ne h]
    exact ClearAt.const _

variable (D : Fin k → Order n r (Fin m))

def RegularAt (p : Fin m → ℝ) :=
  SmoothAngles p ∧ ∀ i, (D i).Admissible (fun j => (F j).chord) p

theorem avoids_regular : Avoids (fun p => RegularAt F D (angles p)) m := by
  have h := Avoids.all (good := fun i p =>
    (D i).Admissible (fun j => (F j).chord) (angles p))
    (fun i => (D i).avoids (fun j => (F j).chord))
  intro j hj p hp
  exact (avoids_sine j hj p hp.1).and (h j hj p hp.2)

variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {d : ℕ}

theorem continuation (h₅ : 5 ≤ n) (h₆ : n ≠ 6) {G : ℕ → Label n A}
    (hw : ∀ p, Prefix G m p → RegularAt F D (angles p) →
      BandProof hn hR d (expression D F d (angles p))) :
    ∀ q, RegularAt F D q → BandProof hn hR d (expression D F d q) := by
  intro q hq
  let p : ℕ → ℝ := fun i => if hi : i < m then q ⟨i,hi⟩ else 0
  have he : angles p = q := funext fun i => by simp [angles,p,i.isLt]
  rw [← he] at hq ⊢
  exact Prefix.continue_moment h₅ h₆ (avoids_regular F D)
    (fun p i => ∏ e, (D i).factor (fun j => (F j).chord) (angles p) e)
    (fun p i => (D i).covector F (angles p))
    (fun _ hj _ hp i => (D i).clear_product _ h₅ (hp.2 i) hj)
    (fun j _ _ hp i => (D i).clear_covector F hp.1 j)
    hw p hq

end Order
end Polygon.Transfer.Shear

