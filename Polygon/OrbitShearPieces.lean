import Polygon.OrbitShearPeriod
import Polygon.OrbitShearBlock

/-! Cutting at the strict visits. Every resulting piece with vertices
is recorded by its actual reflection words and geometric junctions.
A vertex-free path is recorded by its base point and closing word. -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark Real Unfolding
variable {n : ℕ} [NeZero n]

structure Piece (n : ℕ) [NeZero n] where
  start : Leg n
  rest : List (Leg n)
  straight : Chain start rest

def Piece.len (p : Piece n) := total p.start p.rest

lemma Piece.root (hn : 5 ≤ n) (p : Piece n) :
    0 < p.len ∧ p.len ^ 2 ∈ ground n := by
  refine ⟨add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr p.start.nonzero)) ?_,
    total_square hn p.straight⟩
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    exact norm_nonneg _)

def Piece.single (p : Leg n) : Piece n := ⟨p,[],trivial⟩

@[simp] lemma Piece.single_len (p : Leg n) : (Piece.single p).len = p.length 0 := by
  simp [Piece.single,Piece.len,total]

structure Free (n : ℕ) [NeZero n] where
  x : Plane
  word : List (Fin n)
  nonzero : develop word x ≠ x
  parallel : develop word (develop word x) - develop word x = develop word x - x

def Free.len (p : Free n) := dist (develop p.word p.x) p.x

lemma Free.root (hn : 5 ≤ n) (p : Free n) :
    0 < p.len ∧ p.len ^ 2 ∈ ground n :=
  ⟨dist_pos.mpr p.nonzero,period_square (by omega) p.word p.x p.parallel⟩

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Distinct (n : ℕ) (l : ι → ℝ) := Pairwise fun i j =>
  ¬ ∃ c : ground n, l i ^ 2 = l j ^ 2 * c.val^2

theorem no_period (hn : 5 ≤ n) (hr : 3 ≤ Fintype.card ι) {l : ι → ℝ}
    (ha : ∀ i, 0 < l i ∧ l i ^ 2 ∈ ground n) (hd : Distinct n l) (p : Free n) :
    ∑ i, l i ≠ p.len := by
  intro he
  have hh := Radicals.label_forcing (ground n) l (fun _ : Unit => p.len) ha
    (fun _ => p.root hn) hd (by simpa using he) (by simp;omega)
  have hc := hh.1
  simp only [Fintype.card_unit] at hc
  omega

/-- The only geometric input here is isolation of a single straight
chain among the allowed pieces. No hypotheses about the number of
visits, primitivity or diffraction on the second sheet are required. -/
theorem force_pieces (hn : 5 ≤ n) {l : ι → ℝ}
    (ha : ∀ i, 0 < l i ∧ l i ^ 2 ∈ ground n) (hd : Distinct n l)
    {allowed : Piece n → Prop} {copy : ι → Leg n → Prop}
    (hi : ∀ i p, allowed p → p.len = l i → p.rest = [] ∧ copy i p.start)
    (p : κ → Piece n) (hp : ∀ j, allowed (p j))
    (hs : ∑ i, l i = ∑ j, (p j).len) (hc : Fintype.card κ ≤ Fintype.card ι) :
    Fintype.card κ = Fintype.card ι ∧
      (∀ j, (p j).rest = []) ∧
      (∃! f : ι ≃ κ, ∀ i, (p (f i)).len = l i ∧ copy i (p (f i)).start) ∧
      Function.Injective (fun j => (p j).len) ∧
      Distinct n (fun j => (p j).start.length 0) := by
  obtain ⟨he,⟨f,hf,hu⟩,hinj,_⟩ := Radicals.label_forcing (ground n) l
    (fun j => (p j).len) ha (fun j => (p j).root hn) hd hs hc
  have hi' (i) := hi i _ (hp (f i)) (hf i)
  have hlen (i) : (p (f i)).start.length 0 = l i := by
    simpa [Piece.len,total,(hi' i).1] using hf i
  refine ⟨he,?_,⟨f,fun i => ⟨hf i,(hi' i).2⟩,fun g hg => hu g (fun i => (hg i).1)⟩,hinj,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := f.surjective j
    exact (hi' i).1
  intro j k hj
  obtain ⟨i,rfl⟩ := f.surjective j
  obtain ⟨m,rfl⟩ := f.surjective k
  simp only [hlen]
  exact hd (fun h => hj (congrArg f h))

end Polygon.Transfer.Shear
