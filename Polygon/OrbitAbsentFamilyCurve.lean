import Polygon.OrbitMobilePhysical

/-! # Continuous basepoint curves following the verified billiard words

The recorded trajectory keeps every flight and each reflection time.
After rescaling to physical time the only vertex visits of an arm
are its two endpoints. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body} {σ L : ℝ} {hn : 3 ≤ n} {hR : Regular n R}

namespace FamilyCurve
open Shear Shear.Billiard Ray

open HexCurve (glue_continuous glue_right)

/-- The complete piecewise affine trajectory, with the ray parameter
still normalized to one for a whole arm. -/
def Recorded (R : Body) (q : Plane) :
    List (Fin n) → Plane → Plane → ℝ → (ℝ → Plane) → Prop
  | [], p, v, t, f => Ray.Flight R p v t ∧ line p v t = q ∧ f = line p v
  | i::w, p, v, t, f => ∃ s g, Ray.Flight R p v s ∧ line p v s ∈ edge 0 i ∧
      Recorded R q w (line p v s) (reflect 0 i v) (t-s) g ∧ f = HexCurve.glue (line p v) g s

structure Arm (n : ℕ) [NeZero n] (R : Body) (p q : Plane) (t : ℝ) (f : ℝ → Plane) : Prop where
  pos : 0 < t
  continuous : Continuous f
  start : f 0 = p
  finish : f t = q
  inBody : ∀ s ∈ Icc 0 t, f s ∈ R.pts
  noTip : ∀ s ∈ Ioo 0 t, ∀ i : Fin n, f s ≠ tip i

variable {p q v : Plane} {a b t : ℝ} {w : List (Fin n)} {f g : ℝ → Plane}

lemma straight (hn : 3 ≤ n) (hR : Regular n R) (hp : p ∈ R.pts) (hf : Ray.Flight R p v t) :
    Arm n R p (line p v t) t (line p v) := by
  refine ⟨hf.pos,by unfold line; fun_prop,by simp [line],rfl,?_,?_⟩
  · rintro s ⟨hs,ht⟩
    rcases hs.eq_or_lt with rfl|hs
    · simpa [line] using hp
    rcases ht.eq_or_lt with rfl|ht
    · exact R.compact.isClosed.closure_eq ▸ hf.ends.1
    exact interior_subset (hf.inside _ ⟨hs,ht⟩)
  intro s hs i he
  have hi := hf.inside _ hs
  rw [he] at hi
  exact ((regular hn hR).vertex_frontier i).2 hi

lemma Arm.join (h : Arm n R p v a f) (k : Arm n R v q b g)
    (hn : ∀ i : Fin n, v ≠ tip i) : Arm n R p q (a+b) (HexCurve.glue f g a) := by
  have he := h.finish.trans k.start.symm
  refine ⟨add_pos h.pos k.pos,glue_continuous h.continuous k.continuous he,
    (if_pos h.pos.le).trans h.start,?_,?_,?_⟩
  · rw [glue_right he (by linarith [k.pos] : a ≤ a+b),add_sub_cancel_left,k.finish]
  · rintro s ⟨hs,ht⟩
    unfold HexCurve.glue
    split
    · exact h.inBody _ ⟨hs,by assumption⟩
    exact k.inBody _ ⟨by linarith,by linarith⟩
  rintro s ⟨hs,ht⟩ i
  rcases lt_trichotomy s a with ha|rfl|ha
  · rw [HexCurve.glue,if_pos ha.le]
    exact h.noTip _ ⟨hs,ha⟩ i
  · rw [HexCurve.glue,if_pos le_rfl,h.finish]
    exact hn i
  rw [glue_right he ha.le]
  exact k.noTip _ ⟨by linarith,by linarith⟩ i

theorem record (hn : 3 ≤ n) (hR : Regular n R) (hp : p ∈ R.pts) (h : Trip 0 R q p v t w) :
    ∃ f, Recorded R q w p v t f ∧ Arm n R p q t f := by
  have H := regular hn hR
  induction h with
  | stop hf he _ =>
    exact ⟨_,⟨hf,he,rfl⟩,he ▸ straight hn hR hp hf⟩
  | @step p v t s i w hf he _ ih =>
    have h₁ := straight hn hR hp hf
    obtain ⟨g,hg,h₂⟩ := ih (h₁.inBody s ⟨hf.pos.le,le_rfl⟩)
    have hn (j : Fin n) : line p v s ≠ tip j := by
      intro hj
      exact Set.disjoint_left.mp (H.table.noVertex i) he (hj.symm ▸ H.vertex j)
    refine ⟨_,⟨s,g,hf,he,hg,rfl⟩,?_⟩
    simpa only [show s+(t-s)=t by ring] using h₁.join h₂ hn

def Along (R : Body) (A : Leg n) (f : ℝ → Plane) :=
  ∃ g, Recorded R (tip A.finish) A.word (tip A.start) (velocity A 0) 1 g ∧
    f = fun s => g (s/A.length 0)

theorem along (hn : 3 ≤ n) (hR : Regular n R) {A : Leg n} (h : Trajectory R A 0) :
    ∃ f, Along R A f ∧ Arm n R (tip A.start) (tip A.finish) (A.length 0) f := by
  obtain ⟨g,hg,ha⟩ := record hn hR ((regular hn hR).vertex_mem _) h
  have hp : 0 < A.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr A.nonzero)
  refine ⟨_,⟨g,hg,rfl⟩,hp,ha.continuous.comp (continuous_id.div_const _),
    by simpa only [tip,zero_div] using ha.start,by simpa only [tip,div_self hp.ne'] using ha.finish,
    fun s hs => ha.inBody _ ⟨div_nonneg hs.1 hp.le,(div_le_one hp).mpr hs.2⟩,
    fun s hs => ha.noTip _ ⟨div_pos hs.1 hp,(div_lt_one hp).mpr hs.2⟩⟩

structure Chain (σ : ℝ) (R : Body) (p q : Fin n) (t : ℝ) (f : ℝ → Plane) : Prop where
  pos : 0 < t
  continuous : Continuous f
  start : f 0 = tip p
  finish : f t = tip q
  inBody : ∀ s ∈ Icc 0 t, f s ∈ R.pts
  gap : ∀ s ∈ Icc 0 t, ∀ u ∈ Icc 0 t, s < u →
    ∀ i j : Fin n, f s = tip i → f u = tip j → s+σ ≤ u

variable {p q v : Fin n} {a b t : ℝ} {f g : ℝ → Plane}

lemma Arm.chain (h : Arm n R (tip p) (tip q) a f) (ha : σ ≤ a) :
    Chain σ R p q a f := by
  refine ⟨h.pos,h.continuous,h.start,h.finish,h.inBody,?_⟩
  rintro s ⟨hs,_⟩ u ⟨_,hu⟩ hsu i j hi hj
  rcases hs.eq_or_lt with rfl|hs
  · rcases hu.eq_or_lt with rfl|hu
    · simpa only [zero_add] using ha
    exact (h.noTip _ ⟨hsu,hu⟩ j hj).elim
  exact (h.noTip _ ⟨hs,hsu.trans_le hu⟩ i hi).elim

omit [NeZero n] in
lemma Chain.join (h : Chain σ R p v a f) (k : Chain σ R v q b g) :
    Chain σ R p q (a+b) (HexCurve.glue f g a) := by
  have he := h.finish.trans k.start.symm
  refine ⟨add_pos h.pos k.pos,glue_continuous h.continuous k.continuous he,
    (if_pos h.pos.le).trans h.start,?_,?_,?_⟩
  · rw [glue_right he (by linarith [k.pos] : a ≤ a+b),add_sub_cancel_left,k.finish]
  · rintro s ⟨hs,ht⟩
    unfold HexCurve.glue
    split
    · exact h.inBody _ ⟨hs,by assumption⟩
    exact k.inBody _ ⟨by linarith,by linarith⟩
  rintro s ⟨hs,_⟩ u ⟨hu,ht⟩ hsu i j hi hj
  rcases lt_or_ge s a with h₁|h₁
  · rw [HexCurve.glue,if_pos h₁.le] at hi
    rcases le_or_gt u a with h₂|h₂
    · rw [HexCurve.glue,if_pos h₂] at hj
      exact h.gap s ⟨hs,h₁.le⟩ u ⟨hu,h₂⟩ hsu i j hi hj
    exact (h.gap s ⟨hs,h₁.le⟩ a ⟨h.pos.le,le_rfl⟩ h₁ i v hi h.finish).trans h₂.le
  rw [glue_right he h₁] at hi
  rw [glue_right he (h₁.trans hsu.le)] at hj
  have hh := k.gap (s-a) ⟨by linarith,by linarith⟩ (u-a) ⟨by linarith,by linarith⟩
    (by linarith) i j hi hj
  linarith

variable {p q : Fin n} {f : ℝ → Plane} {a : ℝ}

lemma Chain.separate (h : Chain σ R p q L f) (ha : 0 < a) (hb : a < σ) (hc : a ≤ L) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 (L-a),
      InteriorCut n r (f t) ∨ InteriorCut n r (f (t+a)) := by
  have hm (i j : Fin n) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 (L-a),
      r < max (dist (f t) (tip i)) (dist (f (t+a)) (tip j)) := by
    let g := fun t => max (dist (f t) (tip i)) (dist (f (t+a)) (tip j))
    have hg : Continuous g := by unfold g; have := h.continuous; fun_prop
    obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (sub_nonneg.mpr hc)) hg.continuousOn
    have hp : 0 < g t := by
      by_contra! hn
      obtain ⟨hi,hj⟩ := max_le_iff.mp hn
      obtain ⟨ht,hu⟩ := ht
      have hh := h.gap t ⟨ht,by linarith⟩ (t+a) ⟨by linarith,by linarith⟩
        (by linarith) i j (dist_eq_zero.mp (le_antisymm hi dist_nonneg))
          (dist_eq_zero.mp (le_antisymm hj dist_nonneg))
      linarith
    filter_upwards [eventually_lt_nhds hp] with r hr t ht using hr.trans_le (hmin ht)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hm i)] with r hr t ht
  by_cases hi : InteriorCut n r (f t)
  · exact .inl hi
  unfold InteriorCut at hi
  push Not at hi
  obtain ⟨i,hi⟩ := hi
  exact .inr fun j => (lt_max_iff.mp (hr i j t ht)).resolve_left (not_lt.mpr hi)

def sample (P : Subdivision hn hR L) (f : ℝ → Plane) (t : ℝ) (i : Fin (P.n+1)) :=
  HexCurve.glue f f L (t + (i.val:ℝ)*P.t)

lemma sample_time (P : Subdivision hn hR L) {t : ℝ} (ht : t ∈ Icc 0 L)
    (i : Fin (P.n+1)) : t+(i.val:ℝ)*P.t ∈ Icc 0 (L+L-P.t) := by
  have h := mul_le_mul_of_nonneg_right
    (show (i.val:ℝ) ≤ P.n by exact_mod_cast Nat.le_of_lt_succ i.isLt) P.pos.le
  refine ⟨add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg _) P.pos.le),?_⟩
  linarith [P.duration,ht.2]

theorem sampled (P : Subdivision hn hR L) (h : Chain σ R p p L f) (hP : P.t < σ) :
    Continuous (sample P f) ∧
    (∀ t ∈ Icc 0 L, ∀ i, sample P f t i ∈ R.pts) ∧
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 L, Clear n r (sample P f t) := by
  have hh := h.join h
  refine ⟨continuous_pi fun i => hh.continuous.comp
    (continuous_id.add (continuous_const (y:=(i.val:ℝ)*P.t))),?_,?_⟩
  · intro t ht i
    have hu := sample_time P ht i
    exact hh.inBody _ ⟨hu.1,hu.2.trans (sub_le_self _ P.pos.le)⟩
  have hs : P.t ≤ L := by
    linarith [P.duration,mul_nonneg (Nat.cast_nonneg P.n : (0:ℝ) ≤ P.n) P.pos.le]
  filter_upwards [hh.separate P.pos hP (by linarith [h.pos])] with r hr t ht i
  cases i using Fin.cases with
  | zero =>
    have ha := hr _ (sample_time P ht (Fin.last P.n))
    have he : HexCurve.glue f f L (t + ((Fin.last P.n).val:ℝ)*P.t + P.t) =
        HexCurve.glue f f L (t + ((0 : Fin (P.n+1)).val:ℝ)*P.t) := by
      simp only [Fin.val_last,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero,add_assoc,P.duration]
      rw [glue_right (h.finish.trans h.start.symm) (by linarith [ht.1] : L ≤ t+L),
        add_sub_cancel_right,HexCurve.glue,if_pos ht.2]
    rw [he] at ha
    simpa only [previous,Fin.cases_zero,sample] using ha
  | succ i =>
    have ha := hr _ (sample_time P ht i.castSucc)
    simpa only [sample,previous,Fin.cases_succ,Fin.val_castSucc,Fin.val_succ,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using ha

end FamilyCurve
end Polygon.Transfer.NormalForm.Sectors
