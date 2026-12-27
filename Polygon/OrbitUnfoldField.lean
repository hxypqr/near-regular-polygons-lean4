import Polygon.OrbitUnfoldMass

/-! # From physical mixed kernels to uncut fields -/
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

open CornerPlan Mesh
variable {U : Finset (Fin (S.degree+1))} (A : Change Y S w X J m U)
lemma Change.bijection : Set.BijOn A.label (Y.mixedLabels S w X J) (Y.mixedLabels S w X J) := by
  let B := Y.mixedLabels S w X J
  have h : Function.Injective A.label := fun a b hab =>
    funext fun j => (A.perm j).injective (congrFun hab j)
  have he : B.image A.label = B := by
    apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_of_injective B h).ge
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact Fintype.mem_piFinset.mpr fun j => A.member j _ (Fintype.mem_piFinset.mp hv j)
  refine ⟨fun _ hv => Fintype.mem_piFinset.mpr fun j =>
    A.member j _ (Fintype.mem_piFinset.mp hv j),h.injOn,?_⟩
  intro u hu
  exact Finset.mem_image.mp (he.symm ▸ (show u ∈ B from hu) : u ∈ B.image A.label)

variable (F : Mobile Y Z) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (m : Fin (S.degree+1) → Option (Fin n)) (V : Y.SeriesBundle Z S w J)
    (l : Fin (S.degree+1) → Beam.Image)

def field (C D : Cutoff) (k : ℕ) (z : space n) (h : ℝ) (v : CycleSpace S.degree) :=
  Hexagon.Packet.phase (Y.slotPhase S w X J l z v / h) *
    (gate F w m z v.1 * Y.freeInterpolation S w J V l C D k (h,z,v))

variable {S w X J m l}
lemma reflection {U : Finset (Fin (S.degree+1))} (A : Change Y S w X J m U)
    (H : Arena z K) (hc : ∀ j, diskChart z K (X j) d (m j))
    (hl : l ∈ Y.mixedLabels S w X J) (V : Y.SeriesBundle Z S w J) (C D : Cutoff)
    (k : ℕ) (h : ℝ) :
    (Seam.physical K S.degree).indicator (field F S w X J m V (A.label l) C D k z h ∘
      Seam.reflect z m U) = fun v => Hexagon.Packet.phase (Y.slotPhase S w X J l z v / h) *
        F.filled S w J V l C D K k z h v := by
  funext v
  rw [F.filled_indicator, Seam.physical]
  by_cases hv : v ∈ {u : CycleSpace S.degree | ∀ i, u.1 i ∈ interior K.pts}
  · rw [Set.indicator_of_mem hv,Set.indicator_of_mem hv,Function.comp_apply,field,
      A.phase hl,gate_reflect F H hc w U (v:=v) hv,Mesh.split_interpolation]
    simp only [freeInterpolation,A.product hl]
    rfl
  rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem hv,mul_zero]

theorem total (W : Walls Y S w X J m) (H : Arena z K)
    (hc : ∀ j, diskChart z K (X j) d (m j)) (V : Y.SeriesBundle Z S w J)
    (C D : Cutoff) (k : ℕ) (h : ℝ)
    (hs : ∀ v, gate F w m z v ≠ 0 → ∀ j, v j ∈ ball (X j) d)
    (he : ∀ l ∈ Y.mixedLabels S w X J,
      F.filled S w J V l C D K k z h = F.symbol S w J V l C D K k z h)
    (hi : ∀ l ∈ Y.mixedLabels S w X J, Integrable (F.cyclicField S w X J V l C D K k z h)) :
    (∑ l ∈ Y.mixedLabels S w X J, ∫ v, field F S w X J m V l C D k z h v) =
      (↑(Seam.seams m).powerset.card : ℂ) *
        ∑ l ∈ Y.mixedLabels S w X J, ∫ v, F.cyclicField S w X J V l C D K k z h v := by
  apply Mass.transfer hc _ hi
  · intro U hu
    obtain ⟨A⟩ := W.change hu
    refine ⟨_,A.bijection,fun l hl => ?_⟩
    rw [reflection F A H hc hl,he l hl]
    rfl
  intro l _ v hv
  exact hs _ (fun h => hv (by simp [field,h]))


end Polygon.Transfer.NormalForm.Sectors.Unfold
