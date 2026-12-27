import Polygon.OrbitShearMoment
import Polygon.OrbitShearInstantiate

/-! Canonical physical circuits. For every endpoint-compatible list
of label placements, all reflection words, the common length and the
cuts in the normalized expression are constructed from the windings. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Finset OrbitMark
variable {n r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
  {ι : Type} [Fintype ι] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

/-- A single interior cut may be used in the normalized density:
radial cancellation has removed all dependence on its position. -/
def midpoint (C : Circuit n r) (L : ℝ) : C.Cover L where
  count := 1
  weight := fun _ _ => 1
  cut := fun _ _ j => (C.legs j).length 0 / 2
  unity := by simp
  active := by
    intro i t ht hi j
    exact ⟨half_pos (C.length_pos j),half_lt_self (C.length_pos j)⟩

namespace Order
variable (D : Fin k → Order n r ι) (S : Selection n A ι)

lemma common (h₅ : 5 ≤ n) (hr : 3 ≤ r) (O : Order n r ι) (h : O.legal S.F) :
    totalLength (O.instantiate h₅ hr S h).legs 0 = ∑ i, S.length i := by
  rw [totalLength,← Equiv.sum_comp O.lab S.length]
  exact sum_congr rfl (fun j _ => ((O.realizes h₅ hr S h) j).length h₅)

omit [NeZero r] in
lemma total_pos (hr : 3 ≤ r) (O : Order n r ι) : 0 < ∑ i, S.length i := by
  let j := O.lab (⟨0,by omega⟩ : Fin r)
  exact sum_pos (fun i _ => S.data.pos i) ⟨j,mem_univ _⟩

/-- This choice gives each occurrence its own trace summand. -/
def family (h₅ : 5 ≤ n) (hr : 3 ≤ r) (hk : 0 < k) (h : ∀ j, (D j).legal S.F) :
    CircuitFamily n r k where
  order := hr
  L := ∑ i, S.length i
  pos := total_pos S hr (D ⟨0,hk⟩)
  circuits j := (D j).instantiate h₅ hr S (h j)
  common j := common S h₅ hr (D j) (h j)
  cover _ := midpoint _ _

lemma physical_family (h₅ : 5 ≤ n) (hr : 3 ≤ r) (hk : 0 < k)
    (h : ∀ j, (D j).legal S.F) (M : ∀ i, (S.F i).Motion)
    {b : Cutoff} (hb : Hexagon.Packet.Away b)
    (hs : (family D S h₅ hr hk h).Approximation b hn hR) (d : ℕ) :
    BandProof hn hR d (expression D S.F d S.t) :=
  physical h₅ hb hs D (fun j => (D j).realizes h₅ hr S (h j)) M d

end Order

theorem Prefix.physical_family {m : ℕ} {F : ℕ → Label n A} {p : ℕ → ℝ}
    (hp : Prefix F m p) (h₅ : 5 ≤ n) (hr : 3 ≤ r) (hk : 0 < k)
    (D : Fin k → Order n r (Fin m)) (h : ∀ j, (D j).legal (fun i => F i.val))
    (M : ∀ i : Fin m, (F i.val).Motion)
    (hw : ∀ (S : Selection n A (Fin m)) (hf : S.F = (fun i => F i.val)),
      ∃ b : Cutoff, Hexagon.Packet.Away b ∧
        (Order.family D S h₅ hr hk (by rw [hf];exact h)).Approximation b hn hR)
    (d : ℕ) :
    BandProof hn hR d (Order.expression D (fun i => F i.val) d (fun i => p i.val)) := by
  apply hp.physical h₅ D M _ d
  intro S hf
  have hl : ∀ j, (D j).legal S.F := by rw [hf];exact h
  obtain ⟨b,hb,hs⟩ := hw S hf
  exact ⟨Order.family D S h₅ hr hk hl,b,hb,hs,fun j => (D j).realizes h₅ hr S (hl j)⟩

end Polygon.Transfer.Shear
