import Polygon.OrbitShearPrefix
import Polygon.OrbitLabelledWeight

/-! Complete physical prefixes provide isolated label data for the
trace formula. A cut into geometric pieces recovers the order of the
labels uniquely, before quotienting by rotations or reversals. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Unfolding
variable {n m : ℕ} [NeZero n] {A : Piece n → Prop} {ι : Type} [Fintype ι]

structure Selection (n : ℕ) [NeZero n] (A : Piece n → Prop) (ι : Type) where
  F : ι → Label n A
  a : ι → ℕ
  pos : ∀ i, 0 < a i
  iso : ∀ i, (F i).isolated (a i)
  dis : Distinct n (fun i => (F i).len (a i))

theorem Prefix.selection (hn : 5 ≤ n) {F : ℕ → Label n A} {p : ℕ → ℝ}
    (hp : Prefix F m p) :
    ∃ S : Selection n A (Fin m), S.F = (fun i => F i.val) ∧
      ∀ i : Fin m, (S.F i).angleAt (S.a i) = p i.val := by
  obtain ⟨a,ha⟩ := hp
  have hd : Distinct n (fun i : Fin m => (F i.val).len (a i.val)) := by
    intro i j hij
    dsimp only
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h|h
    · rintro ⟨c,hc⟩
      have hc₀ : c.val ≠ 0 := by
        intro hz
        rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero] at hc
        exact (sq_pos_of_pos ((F i.val).root hn (a i.val)).1).ne' hc
      apply (ha j.val j.isLt).2.2.2 i.val h
      refine ⟨⟨c.val⁻¹,(ground n).inv_mem c.property⟩,?_⟩
      rw [hc]
      dsimp
      field_simp
    exact (ha i.val i.isLt).2.2.2 j.val h
  exact ⟨⟨fun i => F i.val,fun i => a i.val,fun i => (ha i.val i.isLt).1,
    fun i => (ha i.val i.isLt).2.2.1,hd⟩,rfl,fun i => (ha i.val i.isLt).2.1.symm⟩

namespace Selection
variable (S : Selection n A ι)

def leg (i : ι) := (S.F i).leg (S.a i)
def copy (i : ι) := (S.F i).copies (S.a i)
def t (i : ι) := (S.F i).angleAt (S.a i)
def length (i : ι) := (S.leg i).length 0

def data : LabelData ι where
  length := S.length
  pos i := norm_pos_iff.mpr (sub_ne_zero.mpr (S.leg i).nonzero)
  hits i := (S.leg i).word.length
  side i := !(S.F i).chord

theorem excludes (hn : 5 ≤ n) (hm : 3 ≤ Fintype.card ι) (p : Free n) :
    ∑ i, S.length i ≠ p.len :=
  no_period hn hm (fun i => (S.F i).root hn (S.a i)) S.dis p

theorem forced (hn : 5 ≤ n) {κ : Type} [Fintype κ] (p : κ → Piece n) (hp : ∀ j, A (p j))
    (hs : ∑ i, S.length i = ∑ j, (p j).len) (hc : Fintype.card κ ≤ Fintype.card ι) :
    Fintype.card κ = Fintype.card ι ∧
      (∀ j, (p j).rest = []) ∧
      (∃! f : ι ≃ κ, ∀ i, (p (f i)).len = S.length i ∧ S.copy i (p (f i)).start) ∧
      Function.Injective (fun j => (p j).len) ∧
      Distinct n (fun j => (p j).start.length 0) :=
  force_pieces hn (fun i => (S.F i).root hn (S.a i)) S.dis S.iso p hp hs hc

end Selection
end Polygon.Transfer.Shear
