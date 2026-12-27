import Polygon.CornerRateAreaLaw

/-! Continuity of planar area and support functions for nested
inscribed convex approximations. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

structure IncreasingFigures (X : Set Plane) where
  S : ℕ → Set Plane
  figure : ∀ n, Figure (S n)
  nested : Monotone S
  dense : closure (⋃ n, S n) = X

namespace IncreasingFigures
variable {X Y : Set Plane} (A : IncreasingFigures X)

lemma sub (n) : A.S n ⊆ X := by
  have h : (⋃ k, A.S k) ⊆ X := fun x hx => A.dense ▸ (show x ∈ closure (⋃ k, A.S k) from subset_closure hx)
  exact (subset_iUnion A.S n).trans h

lemma area_limit (hX : Figure X) :
    Tendsto (fun n => volume.real (A.S n)) atTop (𝓝 (volume.real X)) := by
  have hc : Convex ℝ (⋃ n, A.S n) :=
    A.nested.directed_le.convex_iUnion (fun i => (A.figure i).convex)
  have he : volume (⋃ n, A.S n) = volume X := by
    apply measure_congr
    have hf : ∀ᵐ x ∂volume, x ∉ frontier (⋃ n, A.S n) := by
      rw [ae_iff]
      simpa using hc.addHaar_frontier volume
    filter_upwards [hf] with x hx
    apply propext
    change x ∈ ⋃ n, A.S n ↔ x ∈ X
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact A.sub n hn
    intro h
    by_contra hn
    exact hx ⟨A.dense.symm ▸ h,fun hi => hn (interior_subset hi)⟩
  have ht := tendsto_measure_iUnion_atTop (μ:=volume) A.nested
  rw [he] at ht
  exact (ENNReal.tendsto_toReal hX.compact.measure_ne_top).comp ht

def add (A : IncreasingFigures X) (hX : Figure X) (hY : Figure Y) : IncreasingFigures (Y+X) where
  S n := Y + A.S n
  figure n := hY.add (A.figure n)
  nested := fun _ _ h => Set.add_subset_add_left (A.nested h)
  dense := by
    rw [← Set.add_iUnion]
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.add_subset_add_left (fun _ hx => by
        obtain ⟨n,h⟩ := mem_iUnion.mp hx
        exact A.sub n h)) (hY.add hX).compact.isClosed
    intro z hz
    obtain ⟨y,hy,x,hx,rfl⟩ := Set.mem_add.mp hz
    have hf : Continuous (fun x : Plane => y+x) := by fun_prop
    have hm : y+x ∈ closure ((fun x => y+x) '' (⋃ n, A.S n)) :=
      image_closure_subset_closure_image hf ⟨_,A.dense.symm ▸ hx,rfl⟩
    refine closure_mono ?_ hm
    rintro _ ⟨u,hu,rfl⟩
    exact Set.add_mem_add hy hu

lemma cross_limit (hX : Figure X) (hY : Figure Y) :
    Tendsto (fun n => crossArea Y (A.S n)) atTop (𝓝 (crossArea Y X)) :=
  (((A.add hX hY).area_limit (hY.add hX)).sub_const (volume.real Y)).sub (A.area_limit hX)

lemma support_limit (hX : Figure X) (θ : ℝ) :
    Tendsto (fun n => support (A.S n) θ) atTop (𝓝 (support X θ)) := by
  let f := fun n => support (A.S n) θ
  have h (n) {U : Set Plane} (hU : Figure U) (hs : A.S n ⊆ U) : f n ≤ support U θ := by
    obtain ⟨x,hx,he,_⟩ := support_max (A.figure n).compact (A.figure n).nonempty θ
    exact he.ge.trans (hU.bound θ x (hs hx))
  have hm : Monotone f := fun _ _ hk => h _ (A.figure _) (A.nested hk)
  have hb : BddAbove (range f) := ⟨support X θ,by
    rintro _ ⟨n,rfl⟩
    exact h _ hX (A.sub n)⟩
  have he : (⨆ n, f n) = support X θ := by
    refine le_antisymm (ciSup_le fun n => h n hX (A.sub n)) ?_
    obtain ⟨x,hx,hx',_⟩ := support_max hX.compact hX.nonempty θ
    rw [← hx']
    have hs : (⋃ n, A.S n) ⊆ {x | face θ x ≤ ⨆ n, f n} := by
      intro y hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      exact ((A.figure n).bound θ y hn).trans (le_ciSup hb n)
    have hc := closure_minimal hs (isClosed_le (face θ).continuous_of_finiteDimensional
      continuous_const)
    rw [A.dense] at hc
    exact hc hx
  rw [← he]
  exact tendsto_atTop_ciSup hm hb

end IncreasingFigures
end Polygon.CornerRate
