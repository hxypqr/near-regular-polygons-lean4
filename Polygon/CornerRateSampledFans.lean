import Polygon.CornerRateSampling

/-! Enumeration of the finite samples and passage to the uncut
coordinates used by the physical supporting lines. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

namespace Samples
variable {C : ClosedCut} (A : Samples C)

def size (k) := Fintype.card ↥(A.seq k)
def point (k) : Fin (A.size k) ≃ ↥(A.seq k) := (Fintype.equivFin _).symm
def raw (k) (i : Fin (A.size k)) : ℝ := (A.point k i).val.val

lemma enumerates (k) {b : C.S} (hb : b ∈ A.seq k) :
    ∃ i, A.raw k i = b.val := by
  obtain ⟨i,hi⟩ := (A.point k).surjective ⟨b,hb⟩
  exact ⟨i,by rw [raw,hi]⟩

lemma listed (k) : Listed (A.raw k) where
  ne := ⟨(A.point k).symm ⟨_,A.zero k⟩⟩
  inj := fun _ _ h => (A.point k).injective (Subtype.ext (Subtype.ext h))
  bounds i := C.sub (A.point k i).val.property
  span i := by
    obtain ⟨b,hb,h⟩ := A.cover k _ (C.sub (A.point k i).val.property)
    obtain ⟨j,hj⟩ := A.enumerates k hb
    exact ⟨j,by rw [hj]; exact h⟩

def fan (o : ℝ) : Fans ((fun t => t+o) '' C.S) where
  count := A.size
  angle k i := A.raw k i + o
  gap k := (A.listed k).gap
  order k := (A.listed k).cycle o
  nested := by
    intro k l hkl
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := A.enumerates l (A.nested hkl (A.point k i).property)
    exact ⟨j,congrArg (fun x => x+o) hj⟩
  dense := by
    apply le_antisymm
    · apply closure_mono
      intro x hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      obtain ⟨i,rfl⟩ := hk
      exact ⟨_,(A.point k i).val.property,rfl⟩
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨x,hx,rfl⟩
    let f := fun b : C.S => b.val + o
    have hf : Continuous f := by unfold f; fun_prop
    have hmem : f ⟨x,hx⟩ ∈ closure (f '' ⋃ k, (A.seq k : Set C.S)) :=
      image_closure_subset_closure_image hf (mem_image_of_mem _ (A.dense ⟨x,hx⟩))
    refine closure_mono ?_ hmem
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hb
    obtain ⟨i,hi⟩ := A.enumerates k hk
    exact mem_iUnion.mpr ⟨k,i,congrArg (fun x => x+o) hi⟩

end Samples
end Polygon.CornerRate
