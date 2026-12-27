import Polygon.OrbitCylinderFan
import Polygon.OrbitShearOrbitTarget

/-! # The selected legs belong to the specified atlas in their actual launch frame -/
noncomputable section
namespace Polygon.Transfer.Shear
open Axis Real OrbitMark

variable {n m : ℕ} [NeZero n] {A : Piece n → Prop}

theorem Label.available (hn : 5 ≤ n) (L : Label n A) {a : ℕ} (ha : 0 < a) :
    (canonical hn).available (Piece.single (L.leg a)) := by
  rw [Atlas.single]
  have hθ := ((L.fits _ ha).angles hn ha L.positive L.winding).1
  have hh := (L.fits _ ha).square hn L.winding
  obtain ⟨hx,hy⟩ := signed_coords hn ha L.positive (L.root hn a).1 hh
  have hw := canonical_target hn ha L.positive L.chord
  rw [hx,hy] at hw
  let t := shiftAngle n L.chord a L.b
  have hv : (canonical hn).along t (L.len a) := hw
  rw [bearing,hθ]
  change (canonical hn).along (departure n L.chord t) (L.len a)
  unfold departure
  split
  · have hr := (canonical hn).rotate hv 1
    rw [(rotate_components 1 t (L.len a)).1,(rotate_components 1 t (L.len a)).2,
      Nat.cast_one,one_mul,add_comm t] at hr
    exact hr
  · have hr := canonical_reflects hn hv
    simpa [Atlas.along,dx,dy] using hr

lemma bearing_index {φ t : ℝ} (hp : φ ∈ Set.Icc (0:ℝ) π)
    (ht : t ∈ Set.Ioo (-(π/n)) 0)
    (he : ∃ k : ℤ, φ = k * (π/n) + t ∨ φ = k * (π/n) - t) :
    ∃ k : Fin (n+1), φ = k.val * (π/n) + t ∨ φ = k.val * (π/n) - t := by
  obtain ⟨k,hk⟩ := he
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hf : (n:ℝ)*(π/n) = π := by field_simp
  have ht' : 0 < π/n := by positivity
  have hl : 0 ≤ k := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ -1 by exact_mod_cast (show k ≤ -1 by omega)) ht'.le
    rcases hk with h|h <;> linarith [hp.1,ht.1,ht.2]
  have hu : k ≤ n := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right
      (show (n:ℝ)+1 ≤ k by exact_mod_cast (show (n:ℤ)+1 ≤ k by omega)) ht'.le
    rcases hk with h|h <;> linarith [hp.2,ht.1,ht.2]
  refine ⟨⟨k.toNat,by omega⟩,?_⟩
  have he' : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hl
  simpa only [he'] using hk

end Polygon.Transfer.Shear

