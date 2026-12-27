import Polygon.OrbitHexRadical

/-! # A ring admitting both complex and modular evaluation

First construct the graph of the specialization on the integral
real multiquadratic order. The graph is a ring because the square
relations remove repeated radical factors. -/
noncomputable section
namespace Polygon
namespace Hexagon.Radical
open Real Finset

variable {ι : Type} (p : ι → ℕ) (r : ι → ZMod 10009)
abbrev Field := ZMod 10009

def generator (i : ι) : ℝ × Field := (√(p i),r i)
def mono (s : Finset ι) := ∏ i ∈ s, generator p r i

def lattice := Submodule.span ℤ (Set.range (mono p r))

theorem mono_mem (s : Finset ι) : mono p r s ∈ lattice p r :=
  Submodule.subset_span (Set.mem_range_self s)

theorem generator_sq (hr : ∀ i, r i ^ 2 = p i) (i : ι) :
    generator p r i ^ 2 = (p i : ℝ × Field) := by
  ext
  · simp [generator,Real.sq_sqrt]
  · simp [generator,hr]

theorem lattice_mul (hr : ∀ i, r i ^ 2 = p i) {x y : ℝ × Field}
    (hx : x ∈ lattice p r) (hy : y ∈ lattice p r) : x*y ∈ lattice p r := by
  classical
  refine Submodule.span_induction₂ (p:=fun x y _ _ => x*y ∈ lattice p r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    rw [mono,mono,multiply p _ (generator_sq p r hr),← nsmul_eq_mul]
    exact (lattice p r).nsmul_mem (mono_mem p r _) _
  · intro y _
    rw [zero_mul]
    exact (lattice p r).zero_mem
  · intro x _
    rw [mul_zero]
    exact (lattice p r).zero_mem
  · intro x y z _ _ _ h h'
    rw [add_mul]
    exact (lattice p r).add_mem h h'
  · intro x y z _ _ _ h h'
    rw [mul_add]
    exact (lattice p r).add_mem h h'
  · intro a x y _ _ h
    rw [smul_mul_assoc]
    exact (lattice p r).smul_mem _ h
  · intro a x y _ _ h
    rw [mul_smul_comm]
    exact (lattice p r).smul_mem _ h

def order (hr : ∀ i, r i ^ 2 = p i) : Subring (ℝ × Field) where
  carrier := lattice p r
  zero_mem' := (lattice p r).zero_mem
  one_mem' := by simpa [mono] using mono_mem p r ∅
  add_mem' := (lattice p r).add_mem
  neg_mem' := (lattice p r).neg_mem
  mul_mem' := lattice_mul p r hr

lemma generator_mem (hr : ∀ i, r i ^ 2 = p i) (i : ι) :
    generator p r i ∈ order p r hr := by
  change _ ∈ lattice p r
  simpa [mono] using mono_mem p r {i}

theorem lattice_zero [Fintype ι] (hp : ∀ i, Nat.Prime (p i)) (hi : Function.Injective p)
    {x : ℝ × Field} (hx : x ∈ lattice p r) (hz : x.1 = 0) : x.2 = 0 := by
  classical
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  have he : ∑ s, (a s : base) • word p s = 0 := by
    have hcast (z : ℤ) : ((z : base) : ℝ) = (z:ℝ) := map_intCast base.subtype z
    have hc (z : ℤ) : ((z : ℝ × Field)).1 = (z:ℝ) := map_intCast (RingHom.fst ℝ Field) z
    simpa only [Prod.fst_sum,Prod.fst_mul,Prod.fst_prod,mono,generator,word,
      zsmul_eq_mul,Subfield.smul_def,smul_eq_mul,hcast,hc] using hz
  have hz' := Fintype.linearIndependent_iff.mp (independent p hp hi) _ he
  have h : ∀ s, a s = 0 := fun s => Int.cast_eq_zero.mp (hz' s)
  simp [h]

end Hexagon.Radical
end Polygon
