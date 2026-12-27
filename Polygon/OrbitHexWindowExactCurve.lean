import Polygon.OrbitHexWindowExactWindows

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
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

namespace HexCurve
open Shear Shear.Billiard Ray

def glue (f g : ℝ → Plane) (a t : ℝ) := if t ≤ a then f t else g (t-a)

lemma glue_continuous {f g : ℝ → Plane} {a : ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : f a = g 0) :
    Continuous (glue f g a) := by
  exact Continuous.if_le hf (hg.comp (continuous_id.sub continuous_const))
    continuous_id continuous_const fun x hx => by
      change x = a at hx
      simpa only [Function.comp_apply,id_eq,hx,sub_self] using he

lemma glue_right {f g : ℝ → Plane} {a t : ℝ}
    (he : f a = g 0) (ht : a ≤ t) : glue f g a t = g (t-a) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [glue,he]
  exact if_neg (not_le.mpr h)

/-- The complete piecewise affine trajectory, with the ray parameter
still normalized to one for a whole arm. -/
def Recorded (R : Body) (q : Plane) :
    List (Fin 6) → Plane → Plane → ℝ → (ℝ → Plane) → Prop
  | [], p, v, t, f => Ray.Flight R p v t ∧ line p v t = q ∧ f = line p v
  | i::w, p, v, t, f => ∃ s g, Ray.Flight R p v s ∧ line p v s ∈ edge 0 i ∧
      Recorded R q w (line p v s) (reflect 0 i v) (t-s) g ∧ f = glue (line p v) g s

structure Arm (R : Body) (p q : Plane) (t : ℝ) (f : ℝ → Plane) : Prop where
  pos : 0 < t
  continuous : Continuous f
  start : f 0 = p
  finish : f t = q
  inBody : ∀ s ∈ Icc 0 t, f s ∈ R.pts
  noTip : ∀ s ∈ Ioo 0 t, ∀ i : Fin 6, f s ≠ tip i

variable {p q v : Plane} {a b t : ℝ} {w : List (Fin 6)} {f g : ℝ → Plane}

lemma straight (hR : Regular 6 R) (hp : p ∈ R.pts) (hf : Ray.Flight R p v t) :
    Arm R p (line p v t) t (line p v) := by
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
  exact ((regular (by decide) hR).vertex_frontier i).2 hi

lemma Arm.join (h : Arm R p v a f) (k : Arm R v q b g)
    (hn : ∀ i : Fin 6, v ≠ tip i) : Arm R p q (a+b) (glue f g a) := by
  have he := h.finish.trans k.start.symm
  refine ⟨add_pos h.pos k.pos,glue_continuous h.continuous k.continuous he,
    (if_pos h.pos.le).trans h.start,?_,?_,?_⟩
  · rw [glue_right he (by linarith [k.pos] : a ≤ a+b),add_sub_cancel_left,k.finish]
  · rintro s ⟨hs,ht⟩
    unfold glue
    split
    · exact h.inBody _ ⟨hs,by assumption⟩
    exact k.inBody _ ⟨by linarith,by linarith⟩
  rintro s ⟨hs,ht⟩ i
  rcases lt_trichotomy s a with ha|rfl|ha
  · rw [glue,if_pos ha.le]
    exact h.noTip _ ⟨hs,ha⟩ i
  · rw [glue,if_pos le_rfl,h.finish]
    exact hn i
  rw [glue_right he ha.le]
  exact k.noTip _ ⟨by linarith,by linarith⟩ i

theorem record (hR : Regular 6 R) (hp : p ∈ R.pts) (h : Trip 0 R q p v t w) :
    ∃ f, Recorded R q w p v t f ∧ Arm R p q t f := by
  have H := regular (by decide : 3 ≤ 6) hR
  induction h with
  | stop hf he _ =>
    exact ⟨_,⟨hf,he,rfl⟩,he ▸ straight hR hp hf⟩
  | @step p v t s i w hf he _ ih =>
    have h₁ := straight hR hp hf
    obtain ⟨g,hg,h₂⟩ := ih (h₁.inBody s ⟨hf.pos.le,le_rfl⟩)
    have hn (j : Fin 6) : line p v s ≠ tip j := by
      intro hj
      exact Set.disjoint_left.mp (H.table.noVertex i) he (hj.symm ▸ H.vertex j)
    refine ⟨_,⟨s,g,hf,he,hg,rfl⟩,?_⟩
    simpa only [show s+(t-s)=t by ring] using h₁.join h₂ hn

def Along (R : Body) (A : Leg 6) (f : ℝ → Plane) :=
  ∃ g, Recorded R (tip A.finish) A.word (tip A.start) (velocity A 0) 1 g ∧
    f = fun s => g (s/A.length 0)

theorem along (hR : Regular 6 R) {A : Leg 6} (h : Trajectory R A 0) :
    ∃ f, Along R A f ∧ Arm R (tip A.start) (tip A.finish) (A.length 0) f := by
  obtain ⟨g,hg,ha⟩ := record hR ((regular (by decide) hR).vertex_mem _) h
  have hp : 0 < A.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr A.nonzero)
  refine ⟨_,⟨g,hg,rfl⟩,hp,ha.continuous.comp (continuous_id.div_const _),
    by simpa only [tip,zero_div] using ha.start,by simpa only [tip,div_self hp.ne'] using ha.finish,
    fun s hs => ha.inBody _ ⟨div_nonneg hs.1 hp.le,(div_le_one hp).mpr hs.2⟩,
    fun s hs => ha.noTip _ ⟨div_pos hs.1 hp,(div_lt_one hp).mpr hs.2⟩⟩

theorem length_ge_one (A : Leg 6) : 1 ≤ A.length 0 := by
  obtain ⟨x,y,hxy⟩ := outgoing_mem A
  have hp : 0 < A.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr A.nonzero)
  have h : (1:ℝ) ≤ A.length 0 ^ 2 := by
    have hu := pow_pos hp 2
    rw [norm_integer hxy] at hu ⊢
    have hv : 0 < Packet.Q x y := by exact_mod_cast hu
    exact_mod_cast (show 1 ≤ Packet.Q x y by omega)
  nlinarith

end HexCurve
end Polygon.Transfer.NormalForm.Sectors

