import Polygon.OrbitRouteBound
import Polygon.OrbitShearPieces

/-! # A finite alphabet at bounded travel time, uniform over the marks

This includes open trajectories between marked vertices and the words
of vertex-free closed runs. Vertices and reflection centers are not
assumed to have prescribed time coordinates. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark

theorem finite_lists {α : Type} {s : Set α} (hs : s.Finite) (N : ℕ) :
    {l : List α | (∀ i ∈ l, i ∈ s) ∧ l.length ≤ N}.Finite := by
  induction N with
  | zero =>
    refine (finite_singleton ([] : List α)).subset ?_
    rintro l ⟨_,hl⟩
    exact List.length_eq_zero_iff.mp (by omega)
  | succ N ih =>
    refine ((finite_singleton ([] : List α)).union
      ((hs.prod ih).image (fun p => p.1 :: p.2))).subset ?_
    rintro (_|⟨i,l⟩) ⟨hf,hl⟩
    · exact Or.inl rfl
    · simp only [List.length_cons] at hl
      exact Or.inr ⟨(i,l),⟨hf _ (by simp),fun j hj => hf _ (List.mem_cons_of_mem _ hj),
        Nat.le_of_succ_le_succ hl⟩,rfl⟩

theorem bounded_lists {α : Type} {s : Set α} (hs : s.Finite) (B : ℝ) :
    {l : List α | (∀ i ∈ l, i ∈ s) ∧ (l.length:ℝ) ≤ B}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt B
  refine (finite_lists hs N).subset ?_
  rintro l ⟨hi,hl⟩
  exact ⟨hi,by exact_mod_cast (hl.trans hN.le)⟩

variable {n : ℕ} [NeZero n] {K : Body} {x : space n} {B : ℝ}

def alphabet (n : ℕ) [NeZero n] (B : ℝ) : Set (List (Fin n)) :=
  {w | (w.length:ℝ) ≤ 2+(8/3)*B}

lemma finite_alphabet (n : ℕ) [NeZero n] (B : ℝ) : (alphabet n B).Finite :=
  (bounded_lists (finite_univ (α:=Fin n)) (2+(8/3)*B)).subset fun _ h => ⟨fun _ _ => trivial,h⟩

lemma NearTable.word (H : NearTable x K) {p v : Plane} {L : ℝ} {w : List (Fin n)}
    (h : TimedRun x K p v w L) (hl : L ≤ B) : w ∈ alphabet n B := by
  change (w.length:ℝ) ≤ 2+(8/3)*B
  linarith [H.count h]

def letters (n : ℕ) [NeZero n] (B : ℝ) : Set (Leg n) :=
  {M | M.word ∈ alphabet n B}

theorem finite_letters (n : ℕ) [NeZero n] (B : ℝ) : (letters n B).Finite := by
  let read := fun M : Leg n => (M.start,M.finish,M.word)
  have hi : Function.Injective read := by
    rintro ⟨a,b,w,h⟩ ⟨c,d,q,g⟩ he
    simp [read] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    rfl
  have hf := (finite_univ (α:=Fin n)).prod
    ((finite_univ (α:=Fin n)).prod (finite_alphabet n B))
  exact (hf.preimage hi.injOn).subset fun M h => ⟨trivial,trivial,h⟩

lemma NearTable.letter (H : NearTable x K) {M : Leg n} (h : Trajectory K M x)
    (hl : M.length x ≤ B) : M ∈ letters n B := H.word h.run hl

def road (x : space n) (l : List (Leg n)) := (l.map (fun M => M.length x)).sum

lemma road_nonneg (x : space n) (l : List (Leg n)) : 0 ≤ road x l := by
  unfold road
  exact List.sum_nonneg fun _ h => by
    obtain ⟨M,_,rfl⟩ := List.mem_map.mp h
    exact norm_nonneg _

lemma road_mem {l : List (Leg n)} {M : Leg n} (h : M ∈ l) : M.length x ≤ road x l := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    rw [show road x (q::l) = q.length x + road x l by simp [road]]
    rcases List.mem_cons.mp h with rfl|h'
    · exact le_add_of_nonneg_right (road_nonneg _ _)
    · exact (ih h').trans (le_add_of_nonneg_left (norm_nonneg _))

lemma NearTable.cost (H : NearTable x K) {l : List (Leg n)}
    (h : ∀ M ∈ l, Trajectory K M x) : (l.length:ℝ)*(3/4) ≤ road x l := by
  induction l with
  | nil => simp [road]
  | cons q l ih =>
    rw [show road x (q::l) = q.length x + road x l by simp [road],
      List.length_cons,Nat.cast_succ]
    linarith [ih (fun M hM => h _ (List.mem_cons_of_mem _ hM)),
      H.minimum (h q (List.mem_cons_self ..))]

def chains (n : ℕ) [NeZero n] (B : ℝ) : Set (List (Leg n)) :=
  {l | (∀ M ∈ l, M ∈ letters n B) ∧ (l.length:ℝ) ≤ 4*B/3}

theorem finite_chains (n : ℕ) [NeZero n] (B : ℝ) : (chains n B).Finite :=
  bounded_lists (finite_letters n B) (4*B/3)

lemma NearTable.chain (H : NearTable x K) {l : List (Leg n)}
    (h : ∀ M ∈ l, Trajectory K M x) (hl : road x l ≤ B) : l ∈ chains n B :=
  ⟨fun M hM => H.letter (h _ hM) ((road_mem hM).trans hl),by linarith [H.cost h]⟩

end Polygon.Transfer.Shear.Billiard
