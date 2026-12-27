import Polygon.OrbitShearFamily

/-! Converse to building a circuit. For each cut at strict visits,
the order of the recovered labels is unique. This is uniqueness of
labels only. The two descriptions of a reflected and reversed side
need not be distinct. -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark
variable {n r : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
  {ι : Type} [Fintype ι]

lemma instance_eq (hn : 5 ≤ n) {p q : Leg n} {g : DihedralGroup n} {rev : Bool}
    (h : Copy p q g rev) : instanceLeg hn p g rev = q := by
  cases q with
  | mk s t w he =>
    obtain ⟨hs,ht,hw⟩ := h
    dsimp only at hs ht hw
    subst s t w
    rfl

/-- The aligned one-piece copy, in the geometric input to isolation,
is the reflected, rotated or reversed version of the selected word. -/
def Selection.orbits (S : Selection n A ι) :=
  ∀ i p, S.copy i p → ∃ g rev, Copy (S.leg i) p g rev

def Piece.finish (p : Piece n) := (p.rest.getLast?.getD p.start).finish

theorem Selection.recovery (S : Selection n A ι) (hn : 5 ≤ n)
    (hm : 3 ≤ Fintype.card ι) (hg : S.orbits) (p : Fin r → Piece n)
    (hp : ∀ j, A (p j)) (hj : ∀ j, (p (j-1)).finish = (p j).start.start)
    (hs : ∑ i, S.length i = ∑ j, (p j).len) (hc : r ≤ Fintype.card ι) :
    r = Fintype.card ι ∧ (∀ j, (p j).rest = []) ∧
    (∀ σ : Equiv.Perm (Fin r), (∀ j, (p (σ j)).len = (p j).len) → σ = 1) ∧
    ∃ (O : Order n r ι) (h : O.legal S.F) (hr : 3 ≤ r),
      (O.instantiate hn hr S h).legs = (fun j => (p j).start) ∧
      ∀ D : Order n r ι, (∀ j, Copy (S.leg (D.lab j)) (p j).start
          (D.symm (D.lab j)) (D.rev (D.lab j))) → D.lab = O.lab := by
  obtain ⟨he,hr,⟨f,hf,_⟩,hinj,_⟩ := S.forced hn p hp hs (by simpa using hc)
  rw [Fintype.card_fin] at he
  have hlen (j : Fin r) : (p j).len = (p j).start.length 0 := by
    simp [Piece.len,total,hr j]
  have hfin (j : Fin r) : (p j).finish = (p j).start.finish := by
    simp [Piece.finish,hr j]
  refine ⟨he,hr,fun σ hσ => Equiv.ext (fun j => hinj (hσ j)),?_⟩
  choose g b hb using fun i => hg i _ (hf i).2
  let O : Order n r ι := ⟨f.symm,g,b⟩
  have hd (j) : Copy (S.leg (O.lab j)) (p j).start (O.symm (O.lab j)) (O.rev (O.lab j)) := by
    simpa only [O,Equiv.apply_symm_apply] using hb (f.symm j)
  have hlegs (j) : O.legs hn S j = (p j).start := instance_eq hn (hd j)
  have hends (i) : (S.leg i).finish = stop (S.F i).chord (S.F i).j ∧
      (S.leg i).start = (S.F i).j :=
    ⟨((S.F i).fits _ (S.pos i)).finish,((S.F i).fits _ (S.pos i)).start⟩
  have hl : O.legal S.F := by
    intro j
    have hh := hj j
    rw [hfin,(hd _).finish,(hd _).start,(hends _).1,(hends _).2,(hends _).1,(hends _).2] at hh
    exact hh
  refine ⟨O,hl,hm.trans he.ge,funext hlegs,?_⟩
  intro D hD
  apply Equiv.ext
  intro j
  apply f.injective
  change f (D.lab j) = f (f.symm j)
  rw [Equiv.apply_symm_apply]
  apply hinj
  dsimp only
  rw [(hf _).1,hlen,(hD j).length hn]
  rfl

end Polygon.Transfer.Shear
