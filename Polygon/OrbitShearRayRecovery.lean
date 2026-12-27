import Polygon.OrbitShearRayUnique

/-! Word matching for a competing cut circuit only requires launch
data on the finitely many pieces which actually occur. -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark Billiard
variable {n r : ℕ} [NeZero n] {A : Piece n → Prop} {K : Body}

def Launch (hn : 5 ≤ n) (L M : Leg n) (g : DihedralGroup n) (rev : Bool) :=
  let P := instanceLeg hn L g rev
  P.start = M.start ∧
  InnerProductGeometry.angle (side P.start) (outgoing P) =
    InnerProductGeometry.angle (side M.start) (outgoing M)

lemma physical_copy (hn : 5 ≤ n) (hK : Regular n K) (L : Label n A)
    {a : ℕ} (ha : 0 < a) (ht : Through (L.leg a) 0)
    {M : Leg n} (hm : Trajectory K M 0) (hl : M.length 0 = (L.leg a).length 0)
    {g : DihedralGroup n} {rev : Bool} (hs : Launch hn (L.leg a) M g rev) :
    Copy (L.leg a) M g rev := by
  let P := instanceLeg hn (L.leg a) g rev
  have hc : Copy (L.leg a) P g rev := instance_copy _ _ _ _
  have he : P.word ≠ [] := by
    intro h
    have hh := hc.hits.symm
    rw [h,List.length_nil,List.length_eq_zero_iff] at hh
    exact L.hits hn ha hh
  have hp := (Billiard.physical (regular (by omega) hK) P he).mpr (ht.copy hn hK hc)
  have hd : P.length 0 = M.length 0 := (hc.length hn).trans hl.symm
  have hu : inner ℝ (side P.start) (outgoing P) = inner ℝ (side M.start) (outgoing M) := by
    have ha : InnerProductGeometry.angle (side P.start) (outgoing P) =
        InnerProductGeometry.angle (side M.start) (outgoing M) := hs.2
    have hh : ‖outgoing P‖ = ‖outgoing M‖ := hd
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
      ← InnerProductGeometry.cos_angle_mul_norm_mul_norm,ha,hh,side_unit (by omega),
      side_unit (by omega)]
  have h : P = M := launch_unique hn hK hp hm hs.1 hd hu
  exact h ▸ hc

variable [NeZero r] {ι : Type} [Fintype ι]

theorem Selection.recovery_from_launch (S : Selection n A ι) (hn : 5 ≤ n)
    (hm : 3 ≤ Fintype.card ι) (hK : Regular n K) (ht : S.checked) (p : Fin r → Piece n)
    (hphys : ∀ j, Trajectory K (p j).start 0)
    (hmatch : ∀ i j, S.copy i (p j).start → ∃ g rev,
      Launch hn (S.leg i) (p j).start g rev)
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
  choose g b hm' using fun i => hmatch i (f i) (hf i).2
  have hb (i : ι) : Copy (S.leg i) (p (f i)).start (g i) (b i) := by
    have hl : (p (f i)).start.length 0 = (S.leg i).length 0 :=
      (hlen (f i)).symm.trans (hf i).1
    exact physical_copy hn hK (S.F i) (S.pos i) (ht i) (hphys _) hl (hm' i)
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
