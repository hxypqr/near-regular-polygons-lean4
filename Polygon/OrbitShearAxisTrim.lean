import Polygon.OrbitShearAxisRead

/-! Terminal upper runs can be dropped without changing either
component. A nonzero physical length forces positive multiplicity. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression
local notation "dev" => Compression.develop
variable {n : ℕ}

lemma trim (l : List (Block n)) :
    ∃ z : List (Block n), z <+: l ∧ Normal z ∧ ∀ i, dev z i 0 = dev l i 0 := by
  induction l with
  | nil => exact ⟨[],List.prefix_rfl,trivial,fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨z,hz,hn,he⟩ := ih
    have hc : ∀ i, dev (b :: z) i 0 = dev (b :: l) i 0 := by
      intro i
      change (b.matrix * dev z) i 0 = (b.matrix * dev l) i 0
      simp only [Matrix.mul_apply, he]
    have hp : b :: z <+: b :: l := by
      obtain ⟨t,ht⟩ := hz
      exact ⟨t, by simp [ht]⟩
    cases z with
    | cons c z => exact ⟨_,hp,hn,hc⟩
    | nil =>
      cases b with
      | middle _ _ _ => exact ⟨_,hp,trivial,hc⟩
      | shear i t =>
        fin_cases i
        · refine ⟨[],List.nil_prefix,trivial,fun j => ?_⟩
          rw [← hc]
          fin_cases j <;> simp [Compression.develop, Block.matrix]
        · exact ⟨_,hp,by simp [Compression.Normal],hc⟩

lemma normalize (w : Compression.Chain n) :
    ∃ z : Compression.Chain n, Normal z.blocks ∧ z.square = w.square ∧
      vector z.scalar.val z.blocks = vector w.scalar.val w.blocks := by
  obtain ⟨l,hl,hn,he⟩ := trim w.blocks
  let z := { w with blocks := l, reduced := w.reduced.prefix hl }
  refine ⟨z,hn,?_,?_⟩
  · change w.scalar^2 * direction l = w.scalar^2 * direction w.blocks
    rw [direction, direction, he, he]
  · funext i
    change w.scalar.val * (dev l i 0).val = w.scalar.val * (dev w.blocks i 0).val
    rw [he]

lemma one_le (hn : 5 ≤ n) (w : Compression.Chain n) (hw : 0 < w.square.val) :
    1 ≤ w.scalar.val := by
  by_contra! h
  have hz (i : Fin n) : w.coefficients i = 0 := by
    have hh := (w.coeff_le hn i).trans_lt h
    have hh' : w.coefficients i < 1 := by exact_mod_cast hh
    omega
  have hh := scalar_eq w
  simp [scalar,hz] at hh
  have ha : w.scalar = 0 := Subtype.ext hh.symm
  simp [Compression.Chain.square,ha] at hw

end Polygon.Transfer.Shear.Axis
