import Polygon.OrbitShearOrbitPassage
import Polygon.OrbitShearOrbitSum

/-! # A straight chain is available once its individual legs are available -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open OrbitMark Real
variable {n : ℕ} [NeZero n] {a b t : ℝ}

omit [NeZero n] in
theorem canonical_sum (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (h : (canonical hn).along t a) (g : (canonical hn).along t b) :
    (canonical hn).along t (a+b) := by
  have e : onRay n (dx t a) (dy t a) (b/a) := by
    change (canonical hn).has _ _
    unfold Atlas.along at g
    convert g using 1 <;> simp only [dx,dy] <;> field_simp
  have f := canonical_ray hn (div_pos hb ha) h e
  unfold onRay at f
  unfold Atlas.along
  change Fan.Has n _ _
  convert f using 1 <;> simp only [dx,dy] <;> field_simp

theorem canonical_chain (hn : 5 ≤ n) {p : Leg n} {l : List (Leg n)}
    (hc : Chain p l)
    (h : ∀ q ∈ p :: l, (canonical hn).available (Piece.single q)) :
    (canonical hn).along (bearing p) (total p l) ∧
    (l ≠ [] → (canonical hn).along (bearing p) (total p l - p.length 0)) := by
  induction l generalizing p with
  | nil =>
    have hp := ((canonical hn).single p).mp (h p (List.mem_cons_self ..))
    simpa [total] using hp
  | cons q l ih =>
    obtain ⟨_,hg,ht⟩ := hc
    have hp := ((canonical hn).single p).mp (h p (List.mem_cons_self ..))
    have hh := (ih ht (fun x hx => h x (List.mem_cons_of_mem _ hx))).1
    have e := hh.passage hn (canonical_reflects hn) hg
    have ep : 0 < p.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr p.nonzero)
    have eq : 0 < total q l := (Piece.root hn ⟨q,l,ht⟩).1
    rw [show total p (q::l) = p.length 0 + total q l by simp [total],add_sub_cancel_left]
    exact ⟨canonical_sum hn ep eq hp e,fun _ => e⟩

theorem canonical_available (hn : 5 ≤ n) {P : Piece n}
    (h : ∀ q ∈ P.start :: P.rest, (canonical hn).available (Piece.single q)) :
    (canonical hn).available P := by
  obtain ⟨hg,he⟩ := canonical_chain hn P.straight h
  exact ⟨hg,fun h' => ⟨((canonical hn).single _).mp (h _ (List.mem_cons_self ..)),he h'⟩⟩

end Polygon.Transfer.Shear.Axis

