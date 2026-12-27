import Polygon.OrbitShearRays

/-! Successive extension of physical angular labels. In particular,
the next allowable set need not be uniform over earlier choices. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Filter Topology OrbitMark OrbitMark.Closing Unfolding

variable {n : ℕ} [NeZero n] {A : Piece n → Prop}

/-- The data for one fixed inner exponent. The index for 'copy' is
the full last-twist count, including the lift multiplier 2n. -/
structure Label (n : ℕ) [NeZero n] (A : Piece n → Prop) where
  chord : Bool
  j : Fin n
  b : ℕ
  positive : 0 < b
  leg : ℕ → Leg n
  word : Word ↥(space n)
  winding : Wind chord j word
  fits : ∀ a, 0 < a → Fits chord j word a b (leg a)
  copy : ℕ → Leg n → Prop
  frame : ∃ U : Compression.Target n, Matches chord b U ∧ Frames U A copy

namespace Label

variable (D : Label n A)

def angleAt (a : ℕ) := shiftAngle n D.chord a D.b
def len (a : ℕ) := (D.leg a).length 0
def copies (a : ℕ) := D.copy (2*n*a)
def isolated (a : ℕ) := ∀ w : Piece n, A w → w.len = D.len a → SingleCopy (D.copies a) w

theorem root (hn : 5 ≤ n) (a : ℕ) :
    0 < D.len a ∧ D.len a ^ 2 ∈ ground n :=
  ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (D.leg a).nonzero),length_square (by omega) _⟩

theorem interior (hn : 5 ≤ n) {a : ℕ} (ha : 0 < a) : InteriorEnds (D.leg a) :=
  (D.fits a ha).interior hn ha D.positive D.winding

theorem next (hn : 5 ≤ n) (hne : n ≠ 6) (S : Finset ℝ) :
    ∃ᶠ a in atTop, (0 < a ∧ D.isolated a) ∧
      ∀ Q ∈ S, ¬∃ c : ground n, D.len a ^ 2 = Q*c.val^2 := by
  obtain ⟨U,h,hf⟩ := D.frame
  have he := extensions hn hne h hf D.leg
    (fun a ha => (D.fits a ha).square hn D.winding) S
  exact (he.and_eventually (eventually_gt_atTop 0)).mono
    (fun _ h => ⟨⟨h.2,h.1.2⟩,h.1.1⟩)

end Label

def Prefix (F : ℕ → Label n A) (m : ℕ) (p : ℕ → ℝ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ i < m, 0 < a i ∧ p i = (F i).angleAt (a i) ∧ (F i).isolated (a i) ∧
    ∀ j < i, ¬ ∃ c : ground n, (F i).len (a i) ^ 2 = (F j).len (a j) ^ 2 * c.val^2

theorem zero_prefix (F : ℕ → Label n A) (p : ℕ → ℝ) : Prefix F 0 p :=
  ⟨fun _ => 0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Prefix.extend (hn : 5 ≤ n) (hne : n ≠ 6) {F : ℕ → Label n A} {m : ℕ} {p : ℕ → ℝ}
    (hp : Prefix F m p) :
    ∃ᶠ t in 𝓝[≠] (0:ℝ), Prefix F (m+1) (Function.update p m t) := by
  classical
  obtain ⟨a,ha⟩ := hp
  let S := (Finset.range m).image (fun j => (F j).len (a j) ^ 2)
  have h := (F m).next hn hne S
  have ht : Tendsto (F m).angleAt atTop (𝓝[≠] (0:ℝ)) :=
    shiftAngle_lim hn (F m).positive _
  intro hh
  apply h
  filter_upwards [ht.eventually hh] with k hk
  rintro ⟨⟨hk₀,hk₁⟩,hk₂⟩
  apply hk
  refine ⟨Function.update a m k,?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
  · rw [Function.update_self,Function.update_self]
    refine ⟨hk₀,rfl,hk₁,?_⟩
    intro j hj
    rw [Function.update_of_ne hj.ne]
    exact hk₂ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
  rw [Function.update_of_ne hl.ne,Function.update_of_ne hl.ne]
  obtain ⟨hp,hq,hi',he⟩ := ha i hl
  refine ⟨hp,hq,hi',?_⟩
  intro j hj
  rw [Function.update_of_ne (hj.trans hl).ne]
  exact he j hj

end Polygon.Transfer.Shear
