import Polygon.OrbitSpatialLink

/-! # Iterated support estimates along a closed spatial product -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Tail MeasureTheory Set Filter Topology
variable {g : Plane → ℝ} {s u v : Set Plane} {a b : ℝ}
    {α : Type} {n : ℕ} {S : α → Set Plane} {F G : α → SpatialKernel}

def predecessor (s : Set Plane) (S : α → Set Plane)
    (w : Fin (n+1) → α) (i : Fin (n+1)) : Set Plane :=
  Fin.cases s (fun j => S (w j.castSucc)) i

def atStep (F G : α → SpatialKernel) (w : Fin (n+1) → α) (i : Fin (n+1)) : SpatialKernel :=
  Fin.lastCases (G (w (Fin.last n))) (fun j => F (w j.castSucc)) i

theorem thread_bound (hg : Integrable g) (hp : ∀ y, 0 ≤ g y) (n : ℕ)
    (w : Fin (n+1) → α) (s : Set Plane) (C : Fin (n+1) → ℝ)
    (hc : ∀ i, Link g (predecessor s S w i) (S (w i)) (atStep F G w i) (C i)) :
    Link g s (S (w (Fin.last n))) (thread F G n w) ((∏ i, C i) * (∫ y, g y)^n) := by
  induction n generalizing s with
  | zero =>
    have he := hc 0
    have hx : atStep F G w 0 = G (w 0) := by
      change atStep F G w (Fin.last 0) = _
      rw [atStep,Fin.lastCases_last]
      rfl
    rw [hx] at he
    simp [predecessor] at he
    simpa [thread] using he
  | succ n ih =>
    have he : Link g s (S (w 0)) (F (w 0)) (C 0) := by
      have hx : atStep F G w 0 = F (w 0) := by
        change atStep F G w (Fin.castSucc (0 : Fin (n+1))) = _
        rw [atStep,Fin.lastCases_castSucc]
        rfl
      simpa [hx,predecessor] using hc 0
    have ht := ih (Fin.tail w) (S (w 0)) (Fin.tail C) (by
      intro i
      have hprec : predecessor (S (w 0)) S (Fin.tail w) i = predecessor s S w i.succ := by
        refine Fin.cases ?_ (fun j => ?_) i <;> simp only [predecessor, Fin.cases_succ, Fin.cases_zero,Fin.tail] <;> rfl
      have hstep : atStep F G (Fin.tail w) i = atStep F G w i.succ := by
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [atStep,← Fin.castSucc_succ,Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last,Fin.tail]
      rw [hprec,hstep]
      exact hc i.succ)
    rw [thread,Fin.prod_univ_succ,pow_succ]
    rw [show C 0 * ∏ i : Fin (n+1), C i.succ = C 0 * ∏ i, Fin.tail C i from rfl,
      show ∀ a b c d : ℝ, a * b * (c * d) = a * (b * c) * d by intros; ring]
    exact he.compose ht hg hp

theorem loop_bound (hg : Integrable g) (hp : ∀ y, 0 ≤ g y)
    (w : Fin (n+1) → α) (C : Fin (n+1) → ℝ)
    (hc : ∀ i, Link g (predecessor (S (w (Fin.last n))) S w i)
      (S (w i)) (atStep F G w i) (C i)) :
    ‖loop F G n w‖ ≤ (∏ i, C i) * (∫ y, g y)^(n+1) := by
  rw [pow_succ,← mul_assoc]
  exact (thread_bound hg hp n w _ C hc).closed hg hp

end Polygon.Hexagon.Packet.Spectral.Window
