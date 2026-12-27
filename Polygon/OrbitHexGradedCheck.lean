import Polygon.OrbitHexGradedLetters

/-! A small certificate language for the signed relations on invariant
monomials. Each reduction is checked using ordinary kernel evaluation. -/
namespace Polygon.Hexagon.Graded

def alphabet : List Var := [0,1,2,3,4,5,6,7,8]

def words : ℕ → Var → List W
  | 0, _ => [[]]
  | d+1, low => (alphabet.filter fun i => low ≤ i).flatMap fun i =>
      (words d i).map (i :: ·)

def block (d : ℕ) (i : Var) : List W :=
  ((words d i).map (i :: ·)).filter fun m => weight m == 0

lemma all_letters (i : Var) : i ∈ alphabet := by fin_cases i <;> decide

lemma words_complete (m : W) (low : Var) (hs : m.Pairwise (· ≤ ·)) (hl : ∀ i ∈ m, low ≤ i) :
    m ∈ words m.length low := by
  induction m generalizing low with
  | nil => simp [words]
  | cons i t ih =>
    rw [List.pairwise_cons] at hs
    rw [List.length_cons,words,List.mem_flatMap]
    refine ⟨i,List.mem_filter.mpr ⟨all_letters _,decide_eq_true (hl i (by simp))⟩,?_⟩
    exact List.mem_map.mpr ⟨t,ih i hs.2 hs.1,rfl⟩

lemma block_complete {d : ℕ} {m : W} (hd : m.length = d+1) (hz : weight m = 0) :
    ∃ (i : Var) (l : W), l ∈ block d i ∧ l.Perm m := by
  let f := fun (a b : Var) => decide (a ≤ b)
  have hs : (m.mergeSort f).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le:=f)
      (fun a b c h k => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true k)))
      (fun a b => by simpa [f] using le_total a b) m
    exact h.imp (fun h => of_decide_eq_true h)
  have hp := List.mergeSort_perm m f
  have hl := hp.length_eq.trans hd
  have hw : weight (m.mergeSort f) = 0 := ((hp.map wt).sum_eq).trans hz
  cases he : m.mergeSort f with
  | nil => rw [he] at hl; simp at hl
  | cons i l =>
    rw [he,List.pairwise_cons] at hs
    rw [he,List.length_cons,Nat.succ.injEq] at hl
    rw [he] at hw hp
    refine ⟨i,i::l,List.mem_filter.mpr ⟨?_,by simpa using hw⟩,hp⟩
    exact List.mem_map.mpr ⟨l,hl ▸ words_complete l i hs.2 hs.1,rfl⟩

inductive Cert where
  | keep
  | mirror (t : W)
  | flip (u v t : W)
  | cancel (u v : W)
  | triangle (a b c d e f : W)

def step (m u v : W) : Bool :=
  !u.isEmpty && !v.isEmpty && weight u == 0 && weight v == 0 && m.isPerm (u ++ v)

def check (reps : List W) (m : W) : Cert → Bool
  | .keep => reps.contains m
  | .mirror t => reps.contains t && (twist m).isPerm t
  | .flip u v t => reps.contains t && step m u v && (twist u ++ v).isPerm t
  | .cancel u v => step m u v && (twist u ++ v).isPerm m
  | .triangle a b c d e f => step m a b && step (twist a ++ b) c d &&
      step (twist c ++ d) e f && (twist e ++ f).isPerm m

def audit (reps : List W) : List W → List Cert → Bool
  | [], [] => true
  | m::ms, c::cs => check reps m c && audit reps ms cs
  | _, _ => false

lemma audited {rs : List W} {ms : List W} {cs : List Cert} (h : audit rs ms cs = true) :
    ∀ m ∈ ms, ∃ c, check rs m c = true := by
  induction ms generalizing cs with
  | nil => simp
  | cons m ms ih =>
    cases cs with
    | nil => change false = true at h; contradiction
    | cons c cs =>
      rw [audit,Bool.and_eq_true] at h
      rw [List.forall_mem_cons]
      exact ⟨⟨c,h.1⟩,ih h.2⟩

end Polygon.Hexagon.Graded

