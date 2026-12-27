import Polygon.OrbitHexGradedTable
import Polygon.OrbitHexGradedMatrix

/-! Regrouping the ordered Fourier expansion into the verified sparse
list. Multiplicity is the number of distinct permutations. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open Finset

lemma scan_dropped {L ms : List W} {cs : List Cert} {m : W}
    (hc : complete L ms cs = true) (hm : m ∈ ms) (h : m ∉ L) :
    dropped (scan m ms cs) = true := by
  induction ms generalizing cs with
  | nil => simp at hm
  | cons a l ih =>
    cases cs with
    | nil => change false = true at hc; contradiction
    | cons c t =>
      rw [complete,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hc
      rw [scan]
      split
      · rename_i he; subst a; exact hc.1.resolve_right h
      · rename_i he; exact ih hc.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm he))

lemma outside {i : Fin 6} {m : W} (hl : m.length = i.val+1) (ho : sort m ∉ support i)
    (k : Fin (width i)) : sign i m k = 0 := by
  rw [sign]
  split
  · rename_i hw
    have hd : dropped (certificate i (sort m)) = true := by
      apply scan_dropped (exhaustive i _) _ ho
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
        exact List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨l,ht ▸ words_complete l j hs.2 hs.1,rfl⟩,by simpa using hz⟩
    cases h : certificate i (sort m) <;> rw [h] at hd <;> first | rfl | contradiction
  · rfl

lemma sort_perm {m t : W} (h : m.Perm t) : sort m = sort t :=
  List.Perm.eq_of_pairwise' (sorted _) (sorted _)
    ((List.mergeSort_perm m _).trans (h.trans (List.mergeSort_perm t _).symm))

lemma sign_perm {m t : W} (h : m.Perm t) (i : Fin 6) (k : Fin (width i)) :
    sign i m k = sign i t k := by
  have he : weight m = weight t := (h.map wt).sum_eq
  rw [sign,sign,he,sort_perm h]

def ordered (d : ℕ) : Finset W := univ.image (List.ofFn (n:=d) (α:=Var))
def perms (m : W) := m.permutations'.toFinset

lemma ordered_iff {d : ℕ} {m : W} : m ∈ ordered d ↔ m.length = d := by
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  · rintro rfl
    exact mem_image.mpr ⟨m.get,mem_univ _,List.ofFn_get m⟩

lemma perms_iff {m t : W} : m ∈ perms t ↔ m.Perm t := by
  rw [perms,List.mem_toFinset,List.mem_permutations']

lemma shape {i : Fin 6} {m : W} (h : m ∈ support i) :
    m.length = i.val+1 ∧ sort m = m := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  have h₁ := List.all_eq_true.mp (shapes i) t ht
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h₁
  exact ⟨h₁.1.1,List.Perm.eq_of_pairwise' (sorted _) h₁.2 (List.mergeSort_perm _ _)⟩

lemma perms_disjoint (i : Fin 6) : (↑(support i).toFinset : Set W).PairwiseDisjoint perms := by
  intro u hu v hv hne
  apply Finset.disjoint_left.mpr
  intro m hm hn
  have he := sort_perm ((perms_iff.mp hm).symm.trans (perms_iff.mp hn))
  rw [(shape (i:=i) (List.mem_toFinset.mp hu)).2,(shape (i:=i) (List.mem_toFinset.mp hv)).2] at he
  exact hne he

def prodC (c : Var → ℂ) (m : W) := (m.map c).prod

def summand (i : Fin 6) (k : Fin (width i)) (c : Var → ℂ) (m : W) :=
  (prodC c m).re * (sign i m k : ℝ)

lemma collapse (i : Fin 6) (k : Fin (width i)) (c : Var → ℂ) :
    component i k c = ∑ m ∈ (support i).toFinset,
      ((perms m).card : ℝ) * summand i k c m := by
  have he : component i k c = ∑ m ∈ ordered (i.val+1), summand i k c m := by
    rw [ordered,sum_image List.ofFn_injective.injOn]
    simp only [component,summand,coefficient,prodC,List.map_ofFn,List.prod_ofFn,
      Function.comp_apply]
  have hs : (support i).toFinset.biUnion perms ⊆ ordered (i.val+1) := by
    intro m hm
    obtain ⟨t,ht,hp⟩ := mem_biUnion.mp hm
    exact ordered_iff.mpr ((perms_iff.mp hp).length_eq.trans (shape (i:=i) (List.mem_toFinset.mp ht)).1)
  rw [he,← sum_subset hs ?_,sum_biUnion (perms_disjoint i)]
  · apply sum_congr rfl
    intro t _
    have hh : ∀ m ∈ perms t, summand i k c m = summand i k c t := by
      intro m hm
      have hp := perms_iff.mp hm
      rw [summand,summand,prodC,prodC,(hp.map c).prod_eq,sign_perm hp]
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  · intro m hm ho
    have hn : sort m ∉ support i := by
      intro ha
      exact ho (mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr ha,
        perms_iff.mpr (List.mergeSort_perm m _).symm⟩)
    rw [summand,outside (ordered_iff.mp hm) hn,Int.cast_zero,mul_zero]

def factor (t : Term) (k : ℕ) := if t.column = k then t.factor else 0

theorem sparse (i : Fin 6) (k : Fin (width i)) (c : Var → ℂ) :
    component i k c = ((items i).map fun t =>
      (t.count:ℝ) * ((prodC c t.letters).re * (factor t k.val : ℝ))).sum := by
  rw [collapse,List.sum_toFinset _ (no_dup i),support,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hn := beq_iff_eq.mp (List.all_eq_true.mp (multiplicities i) t ht)
  have hs := beq_iff_eq.mp (List.all_eq_true.mp (signs i k) t ht)
  have h₁ := List.all_eq_true.mp (shapes i) t ht
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h₁
  have h₂ := (shape (i:=i) (List.mem_map.mpr ⟨t,ht,rfl⟩)).2
  simp only [Function.comp_apply,perms,List.card_toFinset,hn,summand,sign,h₁.1.2,if_true,h₂,hs,factor]

end Polygon.Hexagon.Graded

