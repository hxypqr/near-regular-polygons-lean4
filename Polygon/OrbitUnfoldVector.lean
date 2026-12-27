import Polygon.OrbitUnfoldObserved
import Polygon.OrbitDensityArms
import Polygon.OrbitDensityNative

/-! # Resolving every aligned contribution into one of the prescribed arms

Only real spatial weights are accumulated in this file. The dependence on
the displacement and the spectral band is restored by a linear map. -/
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

open Mesh CornerPlan Stage
open scoped Fin.CommRing
set_option maxHeartbeats 650000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

variable {k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {δ : Accuracy Q} {G : Tuned B Q ℓ η} {ι : Type}
open CornerCutoff


open CutOrder
abbrev Channel (k : ℕ) := Fin k → ℝ

def evaluate (f : Fin k → ℂ) : Channel k →ₗ[ℝ] ℂ where
  toFun a := ∑ i, a i • f i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum,mul_assoc]

def tone (B : CircuitFamily n r k) (C : Cutoff) (y : space n) (i : Fin k) :=
  CircuitFamily.scalar r 1 * (B.W i • Hexagon.Packet.profile C (B.first i y))

lemma evaluate_single (i : Fin k) (a : ℝ) (f : Fin k → ℂ) :
    evaluate f (Pi.single i a) = a • f i := by
  change (∑ j, (Pi.single i a : Channel k) j • f j) = _
  rw [Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ hj
    simp [hj]
  simp

variable {S₁ : Window.Schedule (Q.n+1)} {w₁ : G.Y.SlotWord S₁}
    {p : Spot G.Y G.Z ℓ η δ S₁ w₁} {u : Fin (S₁.degree+1) → Beam.Image}
    {m₁ : Fin (S₁.degree+1) → Option (Fin n)}
    (ha : ClassifiedArms G δ)

def index (ha : ClassifiedArms G δ) (hp : p.Fixed r)
    (I : Mesh.Seed Q S₁ (G.Y.A.edge ∘ w₁) p.center u) :=
  (ha _ _ p hp u I).choose_spec.choose

def vector (m₁ : Fin (S₁.degree+1) → Option (Fin n)) (hp : p.Fixed r)
    (u : Fin (S₁.degree+1) → Beam.Image) : Channel k :=
  if I : Mesh.Seed Q S₁ (G.Y.A.edge ∘ w₁) p.center u then
    Pi.single (index ha hp I) (∫ t, I.clock G.F rfl m₁ t) else 0

theorem evaluate_vector (hd : Resolves ℓ δ) (hp : p.Fixed r)
    (hw : w₁ ∈ G.Y.surviving ℓ G.Z S₁) (hm : Sheet p m₁) (hu : u ∈ p.sheet)
    (x : space n) (s : ℝ) :
    evaluate (tone B G.C (s • x)) (vector ha m₁ hp u) =
      entry p G.F m₁ (adjusted B G.hc) G.D u x s := by
  unfold vector entry
  split
  next I =>
    have ht := hm.2.self_of_nhds
    rw [regular_zero hn hR] at ht
    have he := atlas hp (NeZero.pos r) hd hu G.F w₁ rfl hw p.centered m₁ hm.1 ht
      (openBundle hp.strict) (openBundle_open hp.strict) (adjusted_away B G.hc) G.hd.away
      (Stage.tuned_band G p)
    rw [dif_pos I] at he
    have hi := (ha _ _ p hp u I).choose_spec.choose_spec
    rw [evaluate_single]
    exact (he.profile G.hd G.confined x s _ _ hi.1 hi.2).symm
  simp

theorem vector_nonneg (m₁ : Fin (S₁.degree+1) → Option (Fin n)) (hp : p.Fixed r)
    (u : Fin (S₁.degree+1) → Beam.Image) : 0 ≤ vector ha m₁ hp u := by
  intro i
  unfold vector
  split
  next I =>
    rw [Pi.single_apply]
    split
    · exact integral_nonneg (I.clock_nonneg G.F rfl m₁)
    exact le_rfl
  exact le_rfl


end Polygon.Transfer.NormalForm.Sectors.Unfold
