import Polygon.OrbitRouteTriple

/-! # Uniform reflection counts on a moving neighborhood

A run records just the proper impacts and their travel budget. It is
valid for arbitrary endpoints and speeds, including vertex-free periods.
Every pair of flights after the first costs at least three quarters. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {x : space n} {K : Body} {i j : Fin n}
    {p q v : Plane} {t L : ℝ} {w : List (Fin n)}

def TimedRun (x : space n) (K : Body) : Plane → Plane → List (Fin n) → ℝ → Prop
  | _, _, [], L => 0 ≤ L
  | p, v, i::w, L => ∃ t, Flight K p v t ∧ line p v t ∈ edge x i ∧
      TimedRun x K (line p v t) (reflect x i v) w (L-t*‖v‖)

lemma TimedRun.nonneg (h : TimedRun x K p v w L) : 0 ≤ L := by
  induction w generalizing p v L with
  | nil => exact h
  | cons i w ih =>
    obtain ⟨t,ht,_,h⟩ := h
    linarith only [ih h,mul_nonneg ht.pos.le (norm_nonneg v)]

lemma Trip.run (h : Trip x K q p v t w) : TimedRun x K p v w (t*‖v‖) := by
  induction h with
  | stop hf _ _ => exact mul_nonneg hf.pos.le (norm_nonneg _)
  | @step p v t s i w hf he _ ih =>
    refine ⟨s,hf,he,?_⟩
    rw [mirror_speed,sub_mul] at ih
    exact ih

lemma Trajectory.run {M : Leg n} (h : Trajectory K M x) :
    TimedRun x K (point M.start x) (velocity M x) M.word (M.length x) := by
  have hh := Trip.run h
  rw [one_mul] at hh
  exact hh

namespace NearTable
variable (H : NearTable x K)
include H

lemma count_from_edge (hp : p ∈ edge x i) (h : TimedRun x K p v w L) :
    (w.length:ℝ) ≤ 1 + (8/3)*L := by
  generalize hn : w.length = m
  induction m using Nat.strong_induction_on generalizing p v L w i with
  | h m ih =>
    rw [← hn]
    cases w with
    | nil =>
      have hh := h.nonneg
      simp only [List.length_nil,Nat.cast_zero]
      linarith
    | cons j w =>
      cases w with
      | nil =>
        have hh := h.nonneg
        simp only [List.length_singleton,Nat.cast_one]
        linarith
      | cons k w =>
        obtain ⟨s,hs,hq,t,ht,hr,h'⟩ := h
        have he := H.triple hp hs hq ht hr
        have hu := ih w.length (by simp only [List.length_cons] at hn;omega) hr h' rfl
        rw [mirror_speed] at hu
        simp only [List.length_cons,Nat.cast_succ]
        linarith

theorem count (h : TimedRun x K p v w L) : (w.length:ℝ) ≤ 2 + (8/3)*L := by
  cases w with
  | nil =>
    have hh := h.nonneg
    simp only [List.length_nil,Nat.cast_zero]
    linarith
  | cons i w =>
    obtain ⟨t,ht,hp,h⟩ := h
    have hh := H.count_from_edge hp h
    rw [List.length_cons,Nat.cast_succ]
    linarith [mul_nonneg ht.pos.le (norm_nonneg v)]

lemma corners (hij : i ≠ j) : 3/4 ≤ dist (point i x) (point j x) := by
  have hu : 1 ≤ dist (point i 0) (point j 0) := by
    rw [point_zero,point_zero]
    apply le_of_sq_le_sq _ dist_nonneg
    rw [one_pow]
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with hi|hi
    · exact Chord.single H.size hi
    · rw [dist_comm]
      exact Chord.single H.size hi
  linarith [H.close i,H.close j,dist_comm (point i x) (point i 0),
    dist_triangle (point i 0) (point i x) (point j x),dist_triangle (point i 0) (point j x) (point j 0)]

theorem minimum {M : Leg n} (h : Trajectory K M x) : 3/4 ≤ M.length x := by
  have ht : Trip x K (point M.finish x) (point M.start x) (velocity M x) 1 M.word := h
  cases hw : M.word with
  | nil =>
    have hne : M.start ≠ M.finish := by
      intro he
      apply M.nonzero
      rw [hw,he]
      rfl
    rw [Leg.length,hw,← dist_eq_norm]
    exact H.corners hne.symm
  | cons i w =>
    rw [hw] at ht
    cases ht with
    | @step _ _ _ s _ _ hf he hu =>
      have hh : face x i (point M.start x) ≠ 1 := by
        intro ha
        have hb := H.hit_eq he
        have hc := (H.strict _).mp (hf.inside _ ⟨half_pos hf.pos,half_lt_self hf.pos⟩) i
        rw [line,map_add,map_smul,smul_eq_mul,ha] at hb hc
        linarith
      have h₁ : M.start ≠ i := by intro hi;apply hh;rw [hi];exact (H.ends i).1
      have h₂ : M.start ≠ i+1 := by intro hi;apply hh;rw [hi];exact (H.ends i).2
      have hgap := H.vertex_gap he h₁ h₂
      rw [flight_norm hf.pos] at hgap
      exact hgap.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.pos]))

end NearTable
end Polygon.Transfer.Shear.Billiard
