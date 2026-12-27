import Polygon.OrbitHexGradedRelations

/-! Reading signed coefficients from the checked reductions. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitFactor OrbitMark Module Finset

def codes : Fin 6 → Var → List Cert := ![codes1,codes2,codes3,codes4,codes5,codes6]

lemma audits (i : Fin 6) (j : Var) : audit (reps i) (block i.val j) (codes i j) = true := by
  fin_cases i
  · exact audit1 j
  · exact audit2 j
  · exact audit3 j
  · exact audit4 j
  · exact audit5 j
  · exact audit6 j

def scan (m : W) : List W → List Cert → Cert
  | x::xs, c::cs => if x = m then c else scan m xs cs
  | _, _ => .keep

lemma scan_correct {ms rs : List W} {cs : List Cert} {m : W}
    (h : audit rs ms cs = true) (hm : m ∈ ms) : check rs m (scan m ms cs) = true := by
  induction ms generalizing cs with
  | nil => simp at hm
  | cons x xs ih =>
    cases cs with
    | nil => change false = true at h; contradiction
    | cons c cs =>
      rw [audit,Bool.and_eq_true] at h
      rw [scan]
      split
      · rename_i he; subst x; exact h.1
      · rename_i he; exact ih h.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm he))

def sort (m : W) := m.mergeSort fun x y => decide (x ≤ y)

lemma sorted (m : W) : (sort m).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le:=fun (a b : Var) => decide (a ≤ b))
    (fun a b c h k => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true k)))
    (fun a b => by simpa using le_total a b) m
  exact h.imp (fun h => of_decide_eq_true h)

def certificate (i : Fin 6) (m : W) :=
  scan m (block i.val (m.headD 0)) (codes i (m.headD 0))

lemma cert_valid {i : Fin 6} {m : W} (hl : m.length = i.val+1) (hw : weight m = 0) :
    check (reps i) (sort m) (certificate i (sort m)) = true := by
  apply scan_correct (audits i _)
  have hs := sorted m
  have hp : (sort m).Perm m := List.mergeSort_perm m _
  have ht := hp.length_eq.trans hl
  have hz : weight (sort m) = 0 := ((hp.map wt).sum_eq).trans hw
  cases he : sort m with
  | nil => rw [he] at ht; simp at ht
  | cons j l =>
    rw [he,List.pairwise_cons] at hs
    rw [he,List.length_cons,Nat.succ.injEq] at ht
    rw [he] at hz
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨l,ht ▸ words_complete l j hs.2 hs.1,rfl⟩,by simpa using hz⟩

def pick (m : W) (t : W) : ℤ := if t = m then 1 else 0

def signed (m : W) (c : Cert) (t : W) : ℤ :=
  match c with
  | .keep => pick m t
  | .mirror u => pick u t
  | .flip _ _ u => -pick u t
  | _ => 0

def sign (i : Fin 6) (m : W) (k : Fin (width i)) : ℤ :=
  if weight m = 0 then signed (sort m) (certificate i (sort m)) (rep i k) else 0

lemma unique_rep (i : Fin 6) : Function.Injective (rep i) := by
  unfold Function.Injective
  fin_cases i <;> decide +kernel

variable {ι : Type} [Fintype ι] (A : Invariants 6 ι)

lemma pick_eq {i : Fin 6} {m : W} (h : m ∈ reps i) :
    (∑ k, (pick m (rep i k) : ℝ) • col A i k) = row A m := by
  obtain ⟨k,rfl⟩ := rep_mem h
  simp [pick,(unique_rep i).eq_iff,col,ite_smul]

lemma signed_eq {i : Fin 6} {m : W} {c : Cert} (h : check (reps i) m c = true) :
    (∑ k, (signed m c (rep i k) : ℝ) • col A i k) = row A m := by
  cases c with
  | keep => exact pick_eq A (by simpa [check] using h)
  | mirror t =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem,List.isPerm_iff] at h
    exact (pick_eq A h.1).trans ((row_perm A h.2).symm.trans (row_twist A m))
  | flip a b t =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem,List.isPerm_iff] at h
    rw [step_sound A h.1.2,row_perm A h.2,← pick_eq A h.1.1,← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    ext x
    simp only [signed,Int.cast_neg,_root_.smul_apply,smul_eq_mul,neg_mul]
    rfl
  | cancel a b =>
    simp only [check,Bool.and_eq_true,List.isPerm_iff] at h
    have hz := cancel ((step_sound A h.1).trans (congrArg Neg.neg (row_perm A h.2)))
    simp [signed,hz]
  | triangle a b c d e f =>
    simp only [check,Bool.and_eq_true,List.isPerm_iff] at h
    have hz : row A m = 0 := by
      apply cancel
      calc
        row A m = -row A (twist a ++ b) := step_sound A h.1.1.1
        _ = -row A m := by
          rw [step_sound A h.1.1.2,step_sound A h.1.2,row_perm A h.2,neg_neg]
    simp [signed,hz]

theorem signed_expansion (i : Fin 6) (m : W) (hl : m.length = i.val+1) :
    row A m = ∑ k, (sign i m k : ℝ) • col A i k := by
  by_cases hw : weight m = 0
  · simp only [sign,hw,if_true]
    exact ((signed_eq A (cert_valid hl hw)).trans
      (row_perm A (List.mergeSort_perm m _))).symm
  · simp [sign,hw,row_nonzero_weight A hw]

end Polygon.Hexagon.Graded

