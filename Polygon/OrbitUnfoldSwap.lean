import Polygon.OrbitUnfoldGate

/-! # Flipping any selection of ordinary side cuts in the actual image sum -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open CornerPlan
open scoped Fin.CommRing
def token {k : ℕ} (U : Finset (Fin (k+1))) (j : Fin (k+1)) : ℂ :=
  if j ∈ U then -1 else 1

def before (a : Option Bool) (u : Beam.Image) : Beam.Image :=
  match a with | none => u | some b => left b u

def after (a : Option Bool) (u : Beam.Image) : Beam.Image :=
  match a with | none => u | some b => right b u

def swap (a b : Option Bool) : Beam.Image ≃ Beam.Image where
  toFun u := after b (before a u)
  invFun u := before a (after b u)
  left_inv u := by
    have h₁ : Function.Involutive (before a) := by cases a; exact fun _ => rfl; exact left_left _
    have h₂ : Function.Involutive (after b) := by cases b; exact fun _ => rfl; exact right_right _
    exact (congrArg (before a) (h₂ _)).trans (h₁ _)
  right_inv u := by
    have h₁ : Function.Involutive (before a) := by cases a; exact fun _ => rfl; exact left_left _
    have h₂ : Function.Involutive (after b) := by cases b; exact fun _ => rfl; exact right_right _
    exact (congrArg (after b) (h₁ _)).trans (h₂ _)

def contact (i : Fin n) (x : Plane) (a : Option Bool) :=
  ∀ b, a = some b → x ∈ edge (0:space n) (Wall.side i b)

def act (z : space n) (i : Fin n) (y : Plane) : Option Bool → Plane
  | none => y
  | some e => Wall.mirror z i e y

def parity (a : Option Bool) : ℂ := if a = none then 1 else -1

lemma swap_sign (b c : Option Bool) (u : Beam.Image) :
    Beam.sign (swap b c u) = parity b * parity c * Beam.sign u := by
  cases b <;> cases c <;> simp [swap,after,before,parity,sign_left,sign_right]

lemma Endpoints.swap_spec (H : Endpoints K L) {b c : Option Bool}
    (hb : contact L.edge L.start b) (hc : contact L.edge L.stop c)
    (ha : a ∈ L.images) (z : space n) (x y : Plane) :
    swap b c a ∈ L.images ∧ trail L.edge z (act z L.edge x b) (act z L.edge y c)
      (swap b c a).1 (swap b c a).2 = trail L.edge z x y a.1 a.2 := by
  have hx : before b a ∈ L.images ∧ trail L.edge z (act z L.edge x b) y
      (before b a).1 (before b a).2 = trail L.edge z x y a.1 a.2 := by
    cases b with
    | none => exact ⟨ha,rfl⟩
    | some e => exact ⟨H.left_mem (hb e rfl) ha,H.trail_left (hb e rfl) ha z x y⟩
  cases c with
  | none => exact hx
  | some f => exact ⟨H.right_mem (hc f rfl) hx.1,
      (H.trail_right (hc f rfl) hx.1 z _ _).trans hx.2⟩

lemma squared {k : ℕ} (U : Finset (Fin (k+1))) :
    ∏ j, (token U (previous j) * token U j) = 1 := by
  have h : ∏ j, token U (previous j) = ∏ j, token U j := by
    simp_rw [previous_sub]
    exact Equiv.prod_comp (Equiv.subRight (1 : Fin (k+1))) (token U)
  rw [Finset.prod_mul_distrib,h,←Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by unfold token; split <;> norm_num

end Polygon.Transfer.NormalForm.Sectors.Unfold
