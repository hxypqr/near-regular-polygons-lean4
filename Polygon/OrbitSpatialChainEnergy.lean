import Polygon.Basic

/-! # Transverse energy along a subdivided leg

There are k free cuts and k+1 straight gaps, including the two end gaps.
Eliminating a cut by completing a square adds its resistance to the
next one. The resistance may itself depend on all the heights. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Chain
open Finset Real Filter Topology
open scoped ContDiff
variable {k : ℕ}

abbrev Heights (k : ℕ) := Fin k → ℝ
abbrev Edges (k : ℕ) := Fin (k+1) → ℝ

def pad (z : Heights k) : Edges k := Fin.snoc z 0

def jump (z : Heights k) : Edges k := Fin.cons (pad z 0)
  (fun i : Fin k => pad z i.succ - z i)

def cum (d : Edges k) (i : Fin (k+1)) := ∑ j ∈ Iic i, d j

def pivot (d : Edges k) (i : Fin k) :=
  cum d i.succ / (cum d i.castSucc * d i.succ)

def rotate (d : Edges k) (z : Heights k) (i : Fin k) :=
  √(pivot d i) * (z i - cum d i.castSucc / cum d i.succ * pad z i.succ)

variable {d : Edges k} (hd : ∀ i, 0 < d i)

lemma cum_zero (d : Edges k) : cum d 0 = d 0 := by
  rw [cum,show Iic (0:Fin (k+1)) = {0} by ext; simp]
  simp

lemma cum_last (d : Edges k) : cum d (Fin.last k) = ∑ j, d j := by
  rw [cum,show Iic (Fin.last k) = univ by ext j; simp [Fin.le_last j]]

lemma cum_next (d : Edges k) (i : Fin k) :
    cum d i.succ = cum d i.castSucc + d i.succ := by
  have he : Iic i.succ = insert i.succ (Iic i.castSucc) := by
    ext j
    simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    omega
  rw [cum,cum,he,sum_insert (by simp),add_comm]

include hd in
lemma cum_pos (i : Fin (k+1)) : 0 < cum d i :=
  sum_pos (fun j _ => hd j) ⟨i,mem_Iic.mpr le_rfl⟩

include hd in
lemma pivot_pos (i : Fin k) : 0 < pivot d i :=
  div_pos (cum_pos hd _) (mul_pos (cum_pos hd _) (hd _))

private lemma square_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    (√((a+b)/(a*b)) * (u-a/(a+b)*v))^2 + v^2/(a+b) =
      u^2/a + (v-u)^2/b := by
  rw [mul_pow,sq_sqrt (by positivity)]
  field_simp
  ring

include hd in
theorem energy (z : Heights k) :
    ∑ i, rotate d z i ^ 2 = ∑ i, (jump z i)^2 / d i := by
  let f (i : Fin (k+1)) := (pad z i)^2 / cum d i
  let g (i : Fin (k+1)) := (jump z i)^2 / d i
  have he (i : Fin k) : rotate d z i ^ 2 + f i.succ = f i.castSucc + g i.succ := by
    simp only [rotate,pivot,f,g,cum_next,jump,Fin.snoc_castSucc,pad,Fin.cons_succ]
    exact square_step (cum_pos hd _) (hd _) _ _
  have hsum := Finset.sum_congr (s₁:=univ) rfl (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib] at hsum
  have htel := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have hzero : f 0 = g 0 := by simp [f,g,jump,cum_zero]
  have hend : f (Fin.last k) = 0 := by simp [f,pad]
  change _ = ∑ i, g i
  rw [Fin.sum_univ_succ]
  linarith only [hsum,htel,hzero,hend]

end Polygon.Transfer.NormalForm.Sectors.Chain
