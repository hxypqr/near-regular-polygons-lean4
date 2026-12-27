import Polygon.OrbitShearRayLeg
import Polygon.OrbitCylinderBeam

/-! # Straight-line tests in the unfolded regular polygon

The endpoints of each successive edge must straddle the oriented line
strictly. Their order reverses at every reflection. No global ordering
of intersection times or extra tests against intermediate edges are
required. The finite billiard criterion recovers the physical route. -/

noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real OrbitMark Transfer.Ray
local notation "det" => Polygon.Selection.wedge
variable {n : ℕ} [NeZero n] {K : Body} {p v : Plane} {w : List (Fin n)}

def Crosses (p v : Plane) (s : List (Fin n)) (i : Fin n) : Prop :=
  (-1 : ℝ)^s.length * det v (develop s (vertex n i) - p) < 0 ∧
  0 < (-1 : ℝ)^s.length * det v (develop s (vertex n (i+1)) - p)

def Intercepts (p v : Plane) (w : List (Fin n)) : Prop :=
  ∀ s i t, w = s ++ i :: t → Crosses p v s i

lemma det_mirror (hn : 5 ≤ n) (i : Fin n) (p v z : Plane) :
    det (reflect 0 i v) (z - reflectSide i 0 p) =
      -det v (reflectSide i 0 z - p) := by
  have hh (x y : Plane) : det x y = inner ℝ (J x) y :=
    (Polygon.Selection.inner_turn x y).symm
  have hv : reflect 0 i v = Core.beam i 0 v := by
    simp only [reflect,Core.beam,real_inner_self_eq_norm_sq]
  have hz := Core.beam_sub i 0 (reflectSide i 0 z) p
  rw [mirror_twice (by omega),Core.beam_base hn] at hz
  rw [hh,hh,hv,Core.beam_base hn,hz,map_neg,← Core.flip_J,
    inner_neg_right,LinearIsometryEquiv.inner_map_map]

lemma crosses_cons (hn : 5 ≤ n) (i j : Fin n) (s : List (Fin n)) :
    Crosses p v (i :: s) j ↔ Crosses (reflectSide i 0 p) (reflect 0 i v) s j := by
  simp only [Crosses,det_mirror hn,develop,List.length_cons,pow_succ,
    Function.comp_apply,mul_neg,mul_one,neg_mul]

lemma intercepts_iff (hn : 5 ≤ n) :
    Intercepts p v w ↔ Pass 0 p v w := by
  induction w generalizing p v with
  | nil =>
    simp [Intercepts,Pass]
  | cons i w ih =>
    rw [Pass,← ih]
    constructor
    · intro h
      refine ⟨?_,fun s j t he => (crosses_cons hn i j s).mp (h (i :: s) j t ?_)⟩
      · simpa only [Crosses,signs,point_zero,develop,List.length_nil,pow_zero,
          one_mul,id_eq] using h [] i w rfl
      · rw [he,List.cons_append]
    · rintro ⟨ha,hb⟩ (_|⟨k,s⟩) j t he
      · simp only [List.nil_append,List.cons.injEq] at he
        rw [← he.1]
        simpa only [Crosses,signs,point_zero,develop,List.length_nil,pow_zero,
          one_mul,id_eq] using ha
      · simp only [List.cons_append,List.cons.injEq] at he
        rw [← he.1]
        exact (crosses_cons hn _ _ _).mpr (hb s j t he.2)

lemma Intercepts.snoc (hn : 5 ≤ n) {i : Fin n} (h : Intercepts p v w)
    (hi : Crosses p v w i) : Intercepts p v (w ++ [i]) := by
  induction w generalizing p v with
  | nil =>
    apply (intercepts_iff hn).mpr
    exact ⟨by simpa only [Crosses,signs,point_zero,develop,List.length_nil,pow_zero,
      one_mul,id_eq] using hi,trivial⟩
  | cons j w ih =>
    have hw := (intercepts_iff hn).mp h
    exact (intercepts_iff hn).mpr ⟨hw.1,(intercepts_iff hn).mp
      (ih ((intercepts_iff hn).mpr hw.2) ((crosses_cons hn _ _ _).mp hi))⟩

theorem intercept (hn : 5 ≤ n) (hK : Regular n K) {L : Leg n}
    (hw : L.word ≠ []) (h : Intercepts (vertex n L.start) v L.word)
    (he : develop L.word (vertex n L.finish) = vertex n L.start + v) :
    Trajectory K L 0 := by
  refine (test (regular (by omega) hK) L).mpr ⟨?_,fun e => (hw e).elim⟩
  rw [velocity,develop_eq,point_zero,point_zero,he,add_sub_cancel_left]
  exact (intercepts_iff hn).mp h

theorem Intercepts.trajectory (hn : 5 ≤ n) (hK : Regular n K) {a b : Fin n}
    (hw : w ≠ []) (h : Intercepts (vertex n a) v w)
    (he : develop w (vertex n b) = vertex n a + v) :
    ∃ L : Leg n, L.start = a ∧ L.finish = b ∧ L.word = w ∧
      outgoing L = v ∧ Trajectory K L 0 := by
  have hv : v ≠ 0 := by
    intro hz
    subst v
    cases w with
    | nil => exact hw rfl
    | cons i w =>
      have h₁ := (h [] i w rfl).1
      simp [Polygon.Selection.wedge] at h₁
  have hh : unfolded b w 0 = point a 0 + v := by
    rw [develop_eq,point_zero,point_zero,he]
  let L : Leg n := ⟨a,b,w,by simpa [hh] using hv⟩
  exact ⟨L,rfl,rfl,rfl,by simp [outgoing,L,hh],intercept hn hK hw h he⟩

end Polygon.Transfer.Shear.Billiard
