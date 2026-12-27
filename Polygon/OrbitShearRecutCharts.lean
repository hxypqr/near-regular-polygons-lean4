import Polygon.OrbitShearRecutCentral

/-! # The two remaining geometric charts

Reading needs only the initial ray. Folding is required only for a
central slope, with no full turns and at most one sloping wall per
strip. A single strip never requires a folding argument. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real Billiard
variable {n : ℕ} {K : Body} {x y : ℝ}

lemma Cell.follows.strict {C D : Cell n} (h : C.follows D) :
    ¬C.ends ∧ ¬D.begins := by
  obtain ⟨he,hv,hs,_⟩ := h
  refine ⟨hs.ne,?_⟩
  rw [he,hv] at hs
  exact hs.ne

lemma joined {C D : Cell n} {t : List (Cell n)} (h : (C :: D :: t).IsChain Cell.follows) :
    ∀ E ∈ C :: D :: t, ¬ E.begins ∨ ¬ E.ends := by
  induction t generalizing C D with
  | nil =>
    have hh := (List.isChain_cons_cons.mp h).1.strict
    intro E hE
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hE
    rcases hE with rfl|rfl
    · exact .inr hh.1
    · exact .inl hh.2
  | cons E t ih =>
    obtain ⟨ho,ht⟩ := List.isChain_cons_cons.mp h
    intro F hF
    rcases List.mem_cons.mp hF with rfl|hf
    · exact .inr ho.strict.1
    · exact ih ht F hf

lemma Itinerary.strict {P : Itinerary n} (hp : P.more ≠ []) :
    ∀ C ∈ P.first :: P.more, ¬ C.begins ∨ ¬ C.ends := by
  have hh := P.joins
  cases he : P.more with
  | nil => contradiction
  | cons D t =>
    rw [he] at hh
    exact joined hh

def Itinerary.simple (P : Itinerary n) (x y : ℝ) : Prop :=
  x = width n P.first.j + (P.more.map (fun C => width n C.j)).sum ∧
    ∀ C ∈ P.first :: P.more, C.simple (y/x)

lemma Itinerary.casts.simple {P : Itinerary n} (hn : 5 ≤ n) (h : P.casts x y)
    (hp : P.more ≠ []) (hy : |y| ≤ Twist.c n*x/2) : P.simple x y :=
  ⟨h.1,fun C hC => (h.2 C hC).central hn h.positive hy (Itinerary.strict hp C hC)⟩

variable [NeZero n]

/-- Straight development of a physical trajectory cut by the vertical
chords, with the framing chosen so that the horizontal speed is positive. -/
def Reads (n : ℕ) [NeZero n] (K : Body) :=
  ∀ {L : Leg n} {x y : ℝ}, Trajectory K L 0 → L.word ≠ [] → Framed L x y →
    0 < x → 0 ≤ y → ∃ P : Itinerary n, P.casts x y

/-- Only straight strips and strips with one wall hit appear here. -/
def Folds (n : ℕ) [NeZero n] (K : Body) :=
  ∀ {P : Itinerary n} {x y : ℝ}, P.more ≠ [] → 0 < x → |y| ≤ Twist.c n*x/2 →
    P.simple x y → ∃ M : Leg n, Framed M x y ∧ Trajectory K M 0

theorem trajectory (hn : 5 ≤ n) (hK : Regular n K) (read : Reads n K) (fold : Folds n K)
    {L : Leg n} (ht : Trajectory K L 0) : (canonical hn).available (Piece.single L) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((L.length 0)^2)
  induction m generalizing L with
  | zero =>
    rw [Nat.cast_zero] at hm
    exact False.elim ((sq_nonneg _).not_gt hm)
  | succ m ih =>
    by_cases h₀ : L.length 0 < 2
    · exact direct_available hn (direct hn hK ht h₀)
    by_cases hw : L.word = []
    · exact direct_available hn hw
    obtain ⟨x,y,k,hf,hx,hk,hs,hl⟩ := reflecting_frame hn hK ht hw
    apply (hf.equiv hn).mpr
    have hy : 0 ≤ y := by
      have hp := mul_pos (Twist.trig_pos hn).2.2.2 hx
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith [(abs_le.mp hs).1,mul_le_mul_of_nonneg_right hk' hp.le]
    obtain ⟨P,hP⟩ := read ht hw hf hx hy
    by_cases he : P.more = []
    · exact hP.primitive hn he
    obtain ⟨M,hg,hv⟩ := fold he hx hs ((hP.untwist k).simple hn he hs)
    rw [hg.metric] at hl
    rw [Nat.cast_succ] at hm
    have hq : (M.length 0)^2 < m := by nlinarith [le_of_not_gt h₀]
    have ha := (hg.equiv hn).mp (ih hv hq)
    simpa only [mul_assoc,sub_add_cancel] using Atlas.twists (canonical_reflects hn) ha k

theorem physical (hn : 5 ≤ n) (hK : Regular n K) (read : Reads n K) (fold : Folds n K)
    {P : Piece n} (ht : ∀ L ∈ P.start :: P.rest, L.word = [] ∨ Trajectory K L 0) :
    (canonical hn).available P := by
  apply canonical_available hn
  intro L hL
  exact (ht L hL).elim (direct_available hn) (trajectory hn hK read fold)

end Polygon.Transfer.Shear.Axis.Strips

