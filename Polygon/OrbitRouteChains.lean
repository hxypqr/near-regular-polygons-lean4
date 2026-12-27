import Polygon.OrbitRouteGap

/-! # Uniform isolation including gliding sides and arbitrarily many visits -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Filter Topology Real OrbitMark
variable {n r : ℕ} [NeZero n] {K : Body} {x : space n} {B : ℝ}

/-- Ordered open flights, also permitting a single unreflected chord
along the boundary of a tile. -/
def PhysicalLeg (K : Body) (M : Leg n) (x : space n) : Prop :=
  M.word = [] ∨ Trajectory K M x

lemma NearTable.passage_minimum (H : NearTable x K) {M : Leg n} (h : PhysicalLeg K M x) :
    3/4 ≤ M.length x := by
  rcases h with hw|ht
  · have hne : M.start ≠ M.finish := by
      intro he
      apply M.nonzero
      rw [hw,he]
      rfl
    rw [Leg.length,hw,← dist_eq_norm]
    exact H.corners hne.symm
  · exact H.minimum ht

lemma NearTable.passage_chain (H : NearTable x K) {l : List (Leg n)}
    (h : ∀ M ∈ l, PhysicalLeg K M x) (hl : road x l ≤ B) : l ∈ chains n B := by
  constructor
  · intro M hM
    have hh := (road_mem hM (x:=x)).trans hl
    rcases h _ hM with hw|ht
    · change (M.word.length:ℝ) ≤ 2+(8/3)*B
      rw [hw,List.length_nil,Nat.cast_zero]
      linarith [H.passage_minimum (M:=M) (.inl hw)]
    · exact H.letter ht hh
  · suffices hh : (l.length:ℝ)*(3/4) ≤ road x l by linarith
    clear hl
    induction l with
    | nil => simp [road]
    | cons q l ih =>
      rw [show road x (q::l) = q.length x + road x l by simp [road],
        List.length_cons,Nat.cast_succ]
      linarith [ih (fun M hM => h _ (List.mem_cons_of_mem _ hM)),
        H.passage_minimum (h q (List.mem_cons_self ..))]

def flatten (p : Fin r → Piece n) :=
  (List.ofFn p).flatMap (fun Q => Q.start :: Q.rest)

lemma flatten_mem {p : Fin r → Piece n} {M : Leg n} :
    M ∈ flatten p ↔ ∃ j, M ∈ (p j).start :: (p j).rest := by
  simp [flatten,List.mem_flatMap,List.mem_ofFn]

lemma road_flatten (p : Fin r → Piece n) (x : space n) :
    road x (flatten p) = ∑ j, road x ((p j).start :: (p j).rest) := by
  have hh (l : List (Piece n)) :
      road x (l.flatMap (fun Q => Q.start :: Q.rest)) =
      (l.map (fun Q => road x (Q.start :: Q.rest))).sum := by
    induction l with
    | nil => simp [road]
    | cons q l ih =>
      rw [List.flatMap_cons,List.map_cons,List.sum_cons,← ih]
      simp only [road,List.map_append,List.sum_append]
  rw [flatten,hh,List.map_ofFn,List.sum_ofFn]
  rfl

lemma reference_flatten (p : Fin r → Piece n) :
    road 0 (flatten p) = ∑ j, (p j).len := by
  rw [road_flatten]
  simp [road,Piece.len,total]

/-- The same gap works for every number of visits and every choice of
where to group the visits into pieces. -/
theorem piece_gap (hn : 5 ≤ n) (hK : Regular n K) (L : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ x in 𝓝 (0 : space n), ∀ {r : ℕ} (p : Fin r → Piece n),
      (∀ j, ∀ M ∈ (p j).start :: (p j).rest, PhysicalLeg (OrbitFactor.body (by omega) hK x) M x) →
      |(∑ j, road x ((p j).start :: (p j).rest)) - L| < δ →
      flatten p ∈ chains n (L+1) ∧ (∑ j, (p j).len) = L := by
  obtain ⟨δ,hδ,h₁,hu⟩ := finite_gap (finite_chains n (L+1)) (fun l x => road x l)
    (continuous_road (by omega)) L
  refine ⟨δ,hδ,h₁,?_⟩
  filter_upwards [hu,near_tables hn hK] with x hx H r p hl h
  rw [← road_flatten] at h
  have ht : flatten p ∈ chains n (L+1) := H.passage_chain
    (fun M hM => by obtain ⟨j,hj⟩ := flatten_mem.mp hM;exact hl j M hj)
    (by linarith [(abs_lt.mp h).2])
  exact ⟨ht,(reference_flatten p).symm.trans (hx _ ht h)⟩

end Polygon.Transfer.Shear.Billiard
