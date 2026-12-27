import Polygon.OrbitWordParamConeSlotPrepared

/-! # Arbitrary partial reflection expansion, retaining the exact retarded term elsewhere -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}

open Spectral MeasureTheory

namespace Beam
variable {a b h p : ℝ} {L M : Beam N}


variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (L : ι → Beam N) (A : Finset ι)


def labels (i : ι) := if i ∈ A then (L i).images else {⟨false,0⟩}

def mixed (W : ι → Slab) (z : space N) (h : ℝ)
    (T : ι → ℝ) (l : ι → Image) (i : ι) (x y : Plane) (q : ℝ) :=
  if i ∈ A then sign (l i) * (L i).pulse (l i) (W i) z x y h q (T i)
  else (L i).actual (W i) z x y h q (T i)

def combined (W : ι → Slab) (z : space N) (X Y : ι → Plane)
    (h : ℝ) (P T : ι → ℝ) (i : ι) :=
  if i ∈ A then (L i).model (W i) z (X i) (Y i) h (P i) (T i)
  else (L i).actual (W i) z (X i) (Y i) h (P i) (T i)

def mixedPaths (W : ι → Slab) (z : space N) (X Y : ι → Plane)
    (h : ℝ) (P T : ι → ℝ) :=
  ∑ l ∈ Fintype.piFinset (labels L A), ∏ i, mixed L A W z h T l i (X i) (Y i) (P i)

lemma mixed_eq (W : ι → Slab) (z : space N) (X Y : ι → Plane)
    (h : ℝ) (P T : ι → ℝ) :
    mixedPaths L A W z X Y h P T = ∏ i, combined L A W z X Y h P T i := by
  let g (i : ι) (l : Image) := if i ∈ A then
    sign l * (L i).pulse l (W i) z (X i) (Y i) h (P i) (T i)
    else (L i).actual (W i) z (X i) (Y i) h (P i) (T i)
  rw [←show ∏ i, ∑ j ∈ labels L A i, g i j = mixedPaths L A W z X Y h P T from
    Finset.prod_univ_sum (κ:=fun _ => Image) (labels L A) g]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases he : i ∈ A <;> simp [g,labels,combined,he,model]

end Beam

end Polygon.Transfer.NormalForm.Sectors
