import Polygon.OrbitShearRayMirror

/-! A straight open interval between boundary points is interior
precisely when the two points have no common supporting side. At a
proper hit, an outward line crossing cannot be in the past. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {x : space n} {K : Body}

def clear (x : space n) (p q : Plane) := ∀ i, face x i p < 1 ∨ face x i q < 1

def Entry (x : space n) (K : Body) (p v q : Plane) (t : ℝ) (w : List (Fin n)) : Prop :=
  (p ∈ K.pts.extremePoints ℝ ∧ 0 < t ∧ (w = [] → clear x p q)) ∨
  ∃ i, p ∈ edge x i ∧ face x i v < 0

def Cut (x : space n) (p v : Plane) (i : Fin n) : Prop :=
  0 < face x i v ∧ ∃ s : ℝ, line p v s ∈ edge x i

namespace Arena
variable (H : Arena x K)
include H
variable {p q v : Plane} {t : ℝ} {w : List (Fin n)}

lemma member {i : Fin n} (h : p ∈ edge x i) : p ∈ K.pts := by
  have ht := (H.edge_mem h).1
  rwa [K.compact.isClosed.closure_eq] at ht

lemma open_interval (hp : p ∈ K.pts) (hq : q ∈ K.pts)
    (h : clear x p q) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1-s) • p + s • q ∈ interior K.pts := by
  apply (H.strict _).mpr
  intro i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have h₁ := (H.inside _).mp hp i
  have h₂ := (H.inside _).mp hq i
  have h₃ := sub_pos.mpr hs.2
  rcases h i with hi|hi
  · nlinarith only [mul_lt_of_lt_one_right h₃ hi,mul_le_of_le_one_right hs.1.le h₂]
  · nlinarith only [mul_le_of_le_one_right h₃.le h₁,mul_lt_of_lt_one_right hs.1 hi]

lemma flight (hp : p ∈ K.pts) (ht : 0 < t) (he : line p v t ∈ frontier K.pts)
    (hs : clear x p (line p v t)) : Flight K p v t := by
  refine ⟨ht,?_,he⟩
  intro r hr
  have hm := he.1
  rw [K.compact.isClosed.closure_eq] at hm
  have hrt : r/t ∈ Ioo (0:ℝ) 1 := ⟨div_pos hr.1 ht,(div_lt_one ht).mpr hr.2⟩
  have h := H.open_interval hp hm hs hrt
  rw [line,smul_add,smul_smul,div_mul_cancel₀ _ ht.ne'] at h
  convert h using 1
  unfold line
  module

lemma hit {i : Fin n} {s : ℝ} (h : Entry x K p v q t w)
    (hv : 0 < face x i v) (he : line p v s ∈ edge x i) :
    Flight K p v s := by
  have hh : p ∈ K.pts ∧ p ∉ edge x i := by
    rcases h with ⟨hp,_⟩ | ⟨j,hj,hj'⟩
    · exact ⟨hp.1,fun e => disjoint_left.mp (H.no_vertex i) e hp⟩
    refine ⟨H.member hj,fun e => ?_⟩
    have hij : j = i := H.table.unique hj e
    subst j
    exact hj'.not_ge hv.le
  have hl := H.edge_strict hh.1 hh.2 ⟨s,he⟩ hv
  have hs : 0 < s := by
    have he' := H.hit_eq he
    rw [line,map_add,map_smul,smul_eq_mul] at he'
    exact pos_of_mul_pos_left (by linarith : 0 < s*face x i v) hv.le
  apply H.flight hh.1 hs (H.edge_mem he)
  intro j
  rcases eq_or_ne i j with rfl|hne
  · exact .inl hl
  · exact .inr (H.hit_strict hne he)

lemma finish (h : Entry x K p v q t []) (he : line p v t = q)
    (hq : q ∈ K.pts.extremePoints ℝ) (hf : q ∈ frontier K.pts) :
    Flight K p v t := by
  rcases h with ⟨hp,ht,hc⟩ | ⟨i,hi,hv⟩
  · exact H.flight hp.1 ht (he.symm ▸ hf) (by rw [he];exact hc rfl)
  have hh := H.hit_eq hi
  have hl : face x i q < 1 := by
    refine ((H.inside _).mp hq.1 i).lt_of_ne fun heq => ?_
    rw [← he,line,map_add,map_smul,smul_eq_mul,hh] at heq
    have hz : t = 0 := (mul_eq_zero.mp (by linarith : t*face x i v = 0)).resolve_right hv.ne
    rw [hz,line,zero_smul,add_zero] at he
    exact disjoint_left.mp (H.no_vertex i) hi (he ▸ hq)
  have ht : 0 < t := by
    have hh' := hl
    rw [← he,line,map_add,map_smul,smul_eq_mul,hh] at hh'
    by_contra! hn
    linarith [mul_nonneg_of_nonpos_of_nonpos hn hv.le]
  refine H.flight (H.member hi) ht (he.symm ▸ hf) ?_
  rw [he]
  intro j
  rcases eq_or_ne i j with rfl|hne
  · exact .inr hl
  · exact .inl (H.hit_strict hne hi)

end Arena
end Polygon.Transfer.Shear.Billiard
