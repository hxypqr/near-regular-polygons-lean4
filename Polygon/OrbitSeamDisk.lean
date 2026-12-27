import Polygon.OrbitRouteMovingPhysical
import Polygon.OrbitSeamFrame

/-! # Replacing a product of cut disks by reflected copies of the physical domain
The subsets of seam cuts label the branches. The reflecting hyperplanes
are removed only in this exact identity for a fixed integrable function. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Seam
open Real MeasureTheory Set Metric Shear Shear.Billiard OrbitMark Coherent.Moving
open Hexagon.Packet Hexagon.Packet.Spectral Longitudinal
open scoped Classical
variable {n k : ℕ} [NeZero n] {K : Body} {z : space n}
    {X : Fin (k+1) → Plane} {r : ℝ} {m : Fin (k+1) → Option (Fin n)}
    {f : CycleSpace k → ℂ}

def seams (m : Fin (k+1) → Option (Fin n)) := Finset.univ.filter (fun i => m i ≠ none)

def move (z : space n) (m : Fin (k+1) → Option (Fin n)) (S : Finset (Fin (k+1)))
    (i : Fin (k+1)) : Plane ≃ᵢ Plane :=
  if i ∈ S then Path.iso z (m i).toList else 1

def reflect (z : space n) (m : Fin (k+1) → Option (Fin n)) (S : Finset (Fin (k+1))) :
    CycleSpace k ≃ᵐ CycleSpace k :=
  (MeasurableEquiv.piCongrRight fun i =>
    (move z m S i).toHomeomorph.toMeasurableEquiv).prodCongr (MeasurableEquiv.refl _)

lemma preserving (S : Finset (Fin (k+1))) : MeasurePreserving (reflect z m S) := by
  refine prod_change ?_ (unchanged _)
  exact measurePreserving_pi (fun _ => volume) (fun _ => volume)
    (f:=fun i => (move z m S i).toHomeomorph.toMeasurableEquiv)
    (fun i => Region.preserving (move z m S i))

lemma twice (S : Finset (Fin (k+1))) (v : CycleSpace k) :
    reflect z m S (reflect z m S v) = v := by
  refine Prod.ext (funext fun i => ?_) rfl
  change move z m S i (move z m S i (v.1 i)) = v.1 i
  by_cases hi : i ∈ S
  · simp only [move,if_pos hi]
    cases m i with
    | none => rfl
    | some j => exact bounce_twice _ _ _
  simp only [move,if_neg hi]
  rfl

def physical (K : Body) (k : ℕ) : Set (CycleSpace k) :=
  {v | ∀ i, v.1 i ∈ interior K.pts}

lemma measurable_physical : MeasurableSet (physical K k) := by
  unfold physical
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i => isOpen_interior.measurableSet.preimage
    (show Measurable (fun v : CycleSpace k => v.1 i) by fun_prop)

lemma off_wall (K : Body) (k : ℕ) :
    ∀ᵐ v : CycleSpace k ∂volume, ∀ i, v.1 i ∉ frontier K.pts := by
  have hh : ∀ᵐ y ∂volume, y ∉ frontier K.pts := by
    simpa only [ae_iff,not_not,setOf_mem_eq] using K.convex.addHaar_frontier volume
  have he : ∀ᵐ x : (Fin (k+1) → Plane) ∂volume, ∀ i, x i ∉ frontier K.pts :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (k+1) => (volume : Measure Plane)) i).ae hh
  exact Measure.quasiMeasurePreserving_fst.ae he

def outside (K : Body) (v : CycleSpace k) :=
  Finset.univ.filter fun i => v.1 i ∉ interior K.pts

lemma unique (hc : ∀ i, diskChart z K (X i) r (m i)) {v : CycleSpace k}
    (hv : ∀ i, v.1 i ∈ ball (X i) r) (hw : ∀ i, v.1 i ∉ frontier K.pts) :
    outside K v ∈ (seams m).powerset ∧
    ∀ S ∈ (seams m).powerset, reflect z m S v ∈ physical K k ↔ outside K v = S := by
  have ht (i) (hi : m i = none) : v.1 i ∈ interior K.pts := by
    have h := hc i
    rw [hi] at h
    exact (show ball (X i) r ⊆ interior K.pts from h) (hv i)
  refine ⟨Finset.mem_powerset.mpr (fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun h => (Finset.mem_filter.mp hi).2 (ht i h)⟩),?_⟩
  intro S hS
  have he (i) : (reflect z m S v).1 i ∈ interior K.pts ↔
      (i ∈ outside K v ↔ i ∈ S) := by
    change move z m S i (v.1 i) ∈ interior K.pts ↔ _
    by_cases hi : i ∈ S
    · have h := (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hi)).2
      obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp h
      have hh := hc i
      rw [hj] at hh
      obtain ⟨_,_,_,hh⟩ := hh
      obtain ⟨h₁,h₂,h₃,_⟩ := hh _ (hv i)
      have hd : face z j (v.1 i) ≠ 1 := by
        intro eq
        exact hw i ⟨subset_closure (h₁.mpr eq.le),fun h => (h₂.mp h).ne eq⟩
      simp only [move,hj,outside,Finset.mem_filter,Finset.mem_univ,true_and,hi,iff_true]
      change reflectSide j z (v.1 i) ∈ interior K.pts ↔ _
      rw [h₂,h₃,not_lt]
      exact ⟨le_of_lt,fun h => h.lt_of_ne hd.symm⟩
    simp only [move,outside,Finset.mem_filter,Finset.mem_univ,true_and,hi,iff_false,not_not]
    rfl
  exact ⟨fun h => Finset.ext fun i => (he i).mp (h i),
    fun h i => (he i).mpr (by rw [h])⟩

end Polygon.Transfer.NormalForm.Sectors.Seam
