import Polygon.OrbitRouteAdvance

/-! # A ray outside the angular windows exists throughout the gap

The last straight portion must stay in the polygon, including the
endpoint. Continue at every proper exit and rule out premature
termination by the developed tip estimate and the reflection count. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p v y u x ξ : Plane} {s t a r B : ℝ} {i : Fin n}
    {w : List (Fin n)}

inductive PhysicalSweep (z : space n) (K : Body) :
    Plane → Plane → ℝ → List (Fin n) → Plane → Plane → Prop
  | straight {p v : Plane} {t : ℝ} (ht : 0 ≤ t) (hp : p ∈ K.pts)
      (hi : ∀ s ∈ Ioo 0 t, line p v s ∈ interior K.pts) (he : line p v t ∈ K.pts) :
      PhysicalSweep z K p v t [] (line p v t) v
  | step {p v y u : Plane} {t s : ℝ} {i : Fin n} {l : List (Fin n)}
      (hf : Flight K p v s) (hp : p ∈ K.pts) (he : line p v s ∈ edge z i)
      (tail : PhysicalSweep z K (line p v s) (reflect z i v) (t-s) l y u) :
      PhysicalSweep z K p v t (i :: l) y u

lemma PhysicalSweep.sweep (h : PhysicalSweep z K p v t w y u) : Sweep z K p v t w y u := by
  induction h with
  | straight ht => exact .straight ht
  | step hf _ he _ ih => exact .step hf he ih

lemma PhysicalSweep.ends (h : PhysicalSweep z K p v t w y u) : y ∈ K.pts := by
  induction h with
  | straight _ _ _ he => exact he
  | step _ _ _ _ ih => exact ih

lemma PhysicalSweep.prefix (h : PhysicalSweep z K p v t w y u) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∃ (f l : List (Fin n)) (q d : Plane), w = f ++ l ∧ PhysicalSweep z K p v s f q d := by
  induction h generalizing s with
  | @straight p v t ht hp hi he =>
    refine ⟨[],[],_,_,rfl,.straight hs hp (fun r hr => hi r ⟨hr.1,hr.2.trans_le hst⟩) ?_⟩
    rcases hs.eq_or_lt with h|h
    · simpa [←h,line] using hp
    rcases hst.eq_or_lt with h'|h'
    · exact h'.symm ▸ he
    exact interior_subset (hi _ ⟨h,h'⟩)
  | @step p v y u t r i l hf hp he tail ih =>
    rcases lt_or_ge s r with hsr|hrs
    · refine ⟨[],i::l,_,_,rfl,.straight hs hp (fun b hb => hf.inside b ⟨hb.1,hb.2.trans hsr⟩) ?_⟩
      rcases hs.eq_or_lt with h|h
      · simpa [←h,line] using hp
      exact interior_subset (hf.inside _ ⟨h,hsr⟩)
    obtain ⟨f,g,q,d,hl,hq⟩ := ih (sub_nonneg.mpr hrs) (sub_le_sub_right hst r)
    exact ⟨i::f,g,q,d,by rw [List.cons_append,hl],.step hf hp he hq⟩

namespace Angular.Packet

private def Extends (z : space n) (K : Body) (x d p v : Plane) (s : ℝ)
    (w : List (Fin n)) : Prop :=
  ∀ {t : ℝ} {l y u}, Sweep z K p v t l y u → Sweep z K x d (s+t) (w++l) y u

private lemma Extends.next (h : Extends z K x ξ p v s w)
    (hf : Flight K p v t) (he : line p v t ∈ edge z i) :
    Extends z K x ξ (line p v t) (reflect z i v) (s+t) (w++[i]) := by
  intro b l q d hq
  rw [add_assoc,List.append_assoc,List.singleton_append]
  exact h (.step hf he (by rwa [add_sub_cancel_left]))

variable (Q : Packet z i B r a x ξ) (H : NearTable z K)
include Q H

theorem clearance (hw : Sweep z K x (unitDir ξ) t w y u) (ht : t ≤ B) (j : Fin n) :
    (r+t)*a/16 ≤ dist y (point j z) := by
  have hx := dist_pos.mp (Q.radius.trans_le Q.annulus)
  let d := unitDir (x-point (i+1) z)
  let ρ := dist x (point (i+1) z)
  have he : point (i+1) z + ρ • d = x := by
    unfold ρ d
    rw [dist_eq_norm,radial]
    abel
  have hw' : Sweep z K (point (i+1) z + ρ • d) (unitDir ξ) t w y u := he.symm ▸ hw
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left Q.annulus _) Q.width.1.le) (by norm_num))
    (hw'.away H Q.radius Q.annulus Q.width.1 Q.width.2 (unit_norm (sub_ne_zero.mpr hx))
      (unit_norm Q.nonzero) (Q.outside.separated Q.radius hx) Q.aligned ht j)

private theorem extend_passage (k : ℕ) (h : Extends z K x (unitDir ξ) p v s w)
    (hd : Departure z K p v) (hs : 0 ≤ s) (ht : 0 ≤ t) (hb : s+t ≤ B)
    (hk : 2 + (8/3)*B < (w.length:ℝ) + k) :
    ∃ l y u, PhysicalSweep z K p v t l y u := by
  induction k generalizing p v s t w with
  | zero =>
    have hh := (h (.straight ht)).run
    rw [unit_norm Q.nonzero,mul_one,List.append_nil] at hh
    have hh' := H.count hh
    simp only [Nat.cast_zero] at hk
    linarith
  | succ k ih =>
    by_cases he : line p v t ∈ K.pts
    · exact ⟨[],_,_,.straight ht hd.1 (H.straight_inside hd he) he⟩
    obtain ⟨b,hbt,hf⟩ := H.first_exit hd ht he
    have hh := Q.clearance H (h (.straight hf.pos.le)) (by linarith)
    have hn (j : Fin n) : line p v b ≠ point j z := by
      have hr := Q.radius
      have ha := Q.width.1
      have hp := hf.pos
      exact dist_pos.mp (lt_of_lt_of_le (by positivity) (hh j))
    obtain ⟨j,hj⟩ := H.frontier_side hf.ends hn
    have hk' : 2 + (8/3)*B < ((w++[j]).length:ℝ) + k := by
      simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
      rw [Nat.cast_succ] at hk
      linarith
    obtain ⟨l,y,u,hl⟩ := ih (h.next hf hj) (H.reflect_departure hf hj)
      (add_nonneg hs hf.pos.le) (sub_nonneg.mpr hbt.le) (by linarith) hk'
    exact ⟨j::l,y,u,.step hf hd.1 hj hl⟩

theorem continue_to (hd : Departure z K x (unitDir ξ)) (ht : t ∈ Icc 0 B) :
    ∃ w y u, PhysicalSweep z K x (unitDir ξ) t w y u := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2+(8/3)*B)
  have hh : Extends z K x (unitDir ξ) x (unitDir ξ) 0 [] := by
    intro t l y u h
    simpa using h
  exact Q.extend_passage H k hh hd le_rfl ht.1 (by simpa using ht.2) (by simpa using hk)

end Angular.Packet
end Polygon.Transfer.Shear.Billiard
