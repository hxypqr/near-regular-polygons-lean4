import Polygon.OrbitSpatialAngularPassage

/-! # Localize a strict bracket on each side, keeping the adjoining transition -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

variable {D T U V : Fin (m+4) → Op} {p : ℝ}

def Adjacent (D T U V : Fin (m+4) → Op) (ε : ℝ) :=
  ∀ i, ‖D i * (1-V i) * T i * D (i+1)‖ ≤ ε ∧
    ‖D i * V i * T i * (1-U (i+1)) * D (i+1)‖ ≤ ε

lemma extend_error {X W : Op} (hr : 1 ≤ R) (hp : 0 ≤ p)
    (hx : ‖X‖ ≤ R*p) (hw : ‖W‖ ≤ R) : ‖X * W‖ ≤ R^3*p := by
  have h₀ : 0 ≤ R := zero_le_one.trans hr
  refine (norm_mul_le _ _).trans ((mul_le_mul hx hw (norm_nonneg _) (by positivity)).trans ?_)
  calc
    _ = R^2*p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide)) hp

theorem Adjacent.input (hr : 1 ≤ R) (hp : 0 ≤ p)
    (ht : ∀ i, ‖T i‖ ≤ R) (hv : ∀ i, ‖V i‖ ≤ 1)
    (ha : Adjacent D T U V (R*p)) :
    LocalError (fun i => D i * T i) (fun i => D i * V i * T i) (R^3*p) := by
  intro i
  left
  intro B hb
  have he : D i * T i - D i * V i * T i = D i * (1-V i) * T i := by
    rw [mul_sub,mul_one,sub_mul]
  rw [he]
  rcases hb with rfl | rfl
  · rw [← mul_assoc]
    exact extend_error hr hp (ha i).1 (ht _)
  dsimp only
  rw [mul_assoc (D (i+1)),← mul_assoc]
  exact extend_error hr hp (ha i).1 (clip_left (hv _) (ht _))

theorem Adjacent.output (hr : 1 ≤ R) (hp : 0 ≤ p)
    (ht : ∀ i, ‖T i‖ ≤ R) (hu : ∀ i, ‖U i‖ ≤ 1) (hv : ∀ i, ‖V i‖ ≤ 1)
    (ha : Adjacent D T U V (R*p)) :
    LocalError (fun i => D i * V i * T i) (fun i => U i * D i * V i * T i)
      (R^3*p) := by
  intro i
  right
  intro A hA
  have he : D i * V i * T i - U i * D i * V i * T i =
      (1-U i) * D i * V i * T i := by rw [sub_mul,one_mul,sub_mul,sub_mul]
  have hn := (ha (i-1)).2
  rw [sub_add_cancel] at hn
  have hp' := extend_error hr hp hn (clip_left (hv i) (ht i))
  rw [he]
  rcases hA with rfl | rfl
  · simpa only [mul_assoc] using hp'
  simpa only [mul_assoc] using clip_left (hu (i-1)) hp'

end Polygon.Transfer.NormalForm.Sectors.Angular
