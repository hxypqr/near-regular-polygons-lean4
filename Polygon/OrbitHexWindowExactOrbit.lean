import Polygon.OrbitHexWindowExactCurve

/-! # Interlacing of vertex times on the physical periodic trajectory

Every subinterval of length strictly less than one contains at most
one vertex time, including subintervals crossing the marked vertex. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

namespace HexCurve
open Shear Shear.Billiard

structure Chain (R : Body) (p q : Fin 6) (t : ℝ) (f : ℝ → Plane) : Prop where
  pos : 0 < t
  continuous : Continuous f
  start : f 0 = tip p
  finish : f t = tip q
  inBody : ∀ s ∈ Icc 0 t, f s ∈ R.pts
  gap : ∀ s ∈ Icc 0 t, ∀ u ∈ Icc 0 t, s < u →
    ∀ i j : Fin 6, f s = tip i → f u = tip j → s+1 ≤ u

variable {p q v : Fin 6} {a b t : ℝ} {f g : ℝ → Plane}

lemma Arm.chain (h : Arm R (tip p) (tip q) a f) (ha : 1 ≤ a) :
    Chain R p q a f := by
  refine ⟨h.pos,h.continuous,h.start,h.finish,h.inBody,?_⟩
  rintro s ⟨hs,_⟩ u ⟨_,hu⟩ hsu i j hi hj
  rcases hs.eq_or_lt with rfl|hs
  · rcases hu.eq_or_lt with rfl|hu
    · simpa only [zero_add] using ha
    exact (h.noTip _ ⟨hsu,hu⟩ j hj).elim
  exact (h.noTip _ ⟨hs,hsu.trans_le hu⟩ i hi).elim

lemma Chain.join (h : Chain R p v a f) (k : Chain R v q b g) :
    Chain R p q (a+b) (glue f g a) := by
  have he := h.finish.trans k.start.symm
  refine ⟨add_pos h.pos k.pos,glue_continuous h.continuous k.continuous he,
    (if_pos h.pos.le).trans h.start,?_,?_,?_⟩
  · rw [glue_right he (by linarith [k.pos] : a ≤ a+b),add_sub_cancel_left,k.finish]
  · rintro s ⟨hs,ht⟩
    unfold glue
    split
    · exact h.inBody _ ⟨hs,by assumption⟩
    exact k.inBody _ ⟨by linarith,by linarith⟩
  rintro s ⟨hs,_⟩ u ⟨hu,ht⟩ hsu i j hi hj
  rcases lt_or_ge s a with h₁|h₁
  · rw [glue,if_pos h₁.le] at hi
    rcases le_or_gt u a with h₂|h₂
    · rw [glue,if_pos h₂] at hj
      exact h.gap s ⟨hs,h₁.le⟩ u ⟨hu,h₂⟩ hsu i j hi hj
    exact (h.gap s ⟨hs,h₁.le⟩ a ⟨h.pos.le,le_rfl⟩ h₁ i v hi h.finish).trans h₂.le
  rw [glue_right he h₁] at hi
  rw [glue_right he (h₁.trans hsu.le)] at hj
  have hh := k.gap (s-a) ⟨by linarith,by linarith⟩ (u-a) ⟨by linarith,by linarith⟩
    (by linarith) i j hi hj
  linarith

def cycle (D : Circuit 6 3) (f : Fin 3 → ℝ → Plane) :=
  let a := (D.legs 0).length 0
  glue (glue (f 0) (f 1) a) (f 2) (a + (D.legs 1).length 0)

structure Follows (R : Body) (D : Circuit 6 3) (L : ℝ) (F : ℝ → Plane) : Prop where
  length : totalLength D.legs 0 = L
  route : ∃ f : Fin 3 → ℝ → Plane, (∀ i, Along R (D.legs i) (f i)) ∧ F = cycle D f
  chain : Chain R (D.legs 0).start (D.legs 0).start L F

theorem periodic_curve (hR : Regular 6 R) (D : Circuit 6 3)
    (h : ∀ i, Trajectory R (D.legs i) 0) (hl : totalLength D.legs 0 = L) :
    ∃ F, Follows R D L F := by
  choose f hf ha using fun i => along hR (h i)
  refine ⟨_,hl,⟨f,hf,rfl⟩,?_⟩
  have hh (i) := (ha i).chain (length_ge_one _)
  have h₀ := hh 0
  have h₁ := hh 1
  have h₂ := hh 2
  rw [show (D.legs 0).finish = (D.legs 1).start from D.joins 1] at h₀
  rw [show (D.legs 1).finish = (D.legs 2).start from D.joins 2] at h₁
  rw [show (D.legs 2).finish = (D.legs 0).start from D.joins 0] at h₂
  rw [totalLength,Fin.sum_univ_three] at hl
  rw [← hl]
  exact (h₀.join h₁).join h₂

theorem family_curves (hR : Regular 6 R) (j : Fin 12) :
    ∃ F : Fin 48 → ℝ → Plane, ∀ k,
      Follows R ((Hexagon.Physical.family (trials_pos j)).circuits k)
        (baseLength (trials j)) (F k) := by
  let M := Hexagon.Physical.family (trials_pos j)
  choose F hF using fun k => periodic_curve hR (M.circuits k)
    (family_trajectory hR j k) (M.common k)
  exact ⟨F,hF⟩

end HexCurve
end Polygon.Transfer.NormalForm.Sectors

