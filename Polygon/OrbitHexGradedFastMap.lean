import Polygon.OrbitHexGradedFast
import Polygon.OrbitHexGradedGraph
import Polygon.OrbitHexGradedIteration

/-! Compatibility of the constant-size finite-field jet computation
with specialization of the real unfolded endpoints and derivatives. -/
noncomputable section
namespace Polygon.Hexagon.Graded.Fast
open Physical Concrete OrbitMark Transfer Real

def Lifts (p : Plane) (a : P) := GraphR (p 0) a.1 ∧ GraphR (p 1) a.2
def Lifts₂ (s : State) (b : Jet) := Lifts s.1 b.1 ∧ Lifts s.2 b.2

variable {p r : Plane} {a b : P} {s t : State} {u v : Jet}

lemma Lifts.add (h : Lifts p a) (k : Lifts r b) : Lifts (p+r) (a+b) :=
  ⟨h.1.add k.1,h.2.add k.2⟩
lemma Lifts.sub (h : Lifts p a) (k : Lifts r b) : Lifts (p-r) (a-b) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩
lemma Lifts.smul {c : ℝ} {d : K} (h : Lifts p a) (k : GraphR c d) :
    Lifts (c • p) (scale d a) :=
  ⟨k.mul h.1,k.mul h.2⟩
lemma Lifts.dotLift (h : Lifts p a) (k : Lifts r b) : GraphR (inner ℝ p r) (dot a b) := by
  have he : inner ℝ p r = p 0*r 0 + p 1*r 1 := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
  rw [he]
  exact (h.1.mul k.1).add (h.2.mul k.2)

lemma Lifts₂.add (h : Lifts₂ s u) (k : Lifts₂ t v) : Lifts₂ (s+t) (u+v) :=
  ⟨h.1.add k.1,h.2.add k.2⟩
lemma Lifts₂.sub (h : Lifts₂ s u) (k : Lifts₂ t v) : Lifts₂ (s-t) (u-v) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩
lemma Lifts₂.smul {c : ℝ} {d : K} (h : Lifts₂ s u) (k : GraphR c d) :
    Lifts₂ (c • s) (bothScale d u) :=
  ⟨h.1.smul k,h.2.smul k⟩

lemma root3 : GraphR (√3) 6243 := by
  have h := Graph.ofLift (radical (some none))
  rw [(radical_values _).1,(radical_values _).2] at h
  simpa only [GraphR,prime,Nat.cast_ofNat,Concrete.residue] using h

lemma vertex (i : Label) : Lifts (Polygon.vertex 6 i) (q i) := by
  have h := GraphR.half
  have hs := root3.mul h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by fin_cases i <;> decide)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · have hv : lat 1 0 = !₂[1,0] := by
      ext i; fin_cases i <;> simp [lat]
    rw [v0,hv,show q 0 = (1,0) by decide]
    exact ⟨GraphR.one,GraphR.zero⟩
  · have hv : lat 0 1 = !₂[(2:ℝ)⁻¹,√3*(2:ℝ)⁻¹] := by
      ext i; fin_cases i <;> simp [lat]; ring
    rw [v1,hv,show q 1 = (5005,6243*5005) by decide]
    exact ⟨h,hs⟩
  · have hv : lat (-1) 1 = !₂[-(2:ℝ)⁻¹,√3*(2:ℝ)⁻¹] := by
      ext i; fin_cases i <;> simp [lat] <;> ring
    rw [v2,hv,show q 2 = (-5005,6243*5005) by decide]
    exact ⟨h.neg,hs⟩
  · have hv : lat (-1) 0 = !₂[-1,0] := by
      ext i; fin_cases i <;> simp [lat]
    rw [v3,hv,show q 3 = (-1,0) by decide]
    exact ⟨GraphR.one.neg,GraphR.zero⟩
  · have hv : lat 0 (-1) = !₂[-(2:ℝ)⁻¹,-(√3*(2:ℝ)⁻¹)] := by
      ext i; fin_cases i <;> simp [lat] <;> ring
    rw [v4,hv,show q 4 = (-5005,-(6243*5005)) by decide]
    exact ⟨h.neg,hs.neg⟩
  · have hv : lat 1 (-1) = !₂[(2:ℝ)⁻¹,-(√3*(2:ℝ)⁻¹)] := by
      ext i; fin_cases i <;> simp [lat] <;> ring
    rw [v5,hv,show q 5 = (5005,-(6243*5005)) by decide]
    exact ⟨h,hs.neg⟩

variable {x : V} {y : Label → P}

def Tracks (x : V) (y : Label → P) : Prop := ∀ i, Lifts (OrbitMark.read i x) (y i)

lemma Tracks.initial (h : Tracks x y) (i : Label) :
    Lifts₂ (Polygon.vertex 6 i,OrbitMark.read i x) (start y i) := ⟨vertex i,h i⟩

set_option maxHeartbeats 800000 in
lemma Tracks.hit (h : Tracks x y) (i : Label) (hs : Lifts₂ s u) :
    Lifts₂ (Graded.hit x i s) (step y i u) := by
  have hu : Lifts (side i) (q (i+1) - q i) := (vertex _).sub (vertex _)
  have hw : Lifts (delta i x) (y (i+1) - y i) := (h _).sub (h _)
  have hd := hs.1.sub (vertex i)
  have hz := hs.2.sub (h i)
  have ha := GraphR.two.mul (hu.dotLift hd)
  have hv := (GraphR.two.mul ((hu.dotLift hz).add (hw.dotLift hd))).sub
    (ha.mul ((hu.dotLift hw).add (hw.dotLift hu)))
  unfold Graded.hit
  rw [fire_eq]
  exact ⟨((vertex i).add (hu.smul ha)).sub hd,((h i).add ((hw.smul ha).add (hu.smul hv))).sub hz⟩

lemma Tracks.run (h : Tracks x y) (w : Word) (hs : Lifts₂ s u) :
    Lifts₂ (applyWord x w s) (Fast.run y w u) := by
  induction w with
  | nil => exact hs
  | cons i w ih => exact h.hit _ ih

lemma Tracks.jump (h : Tracks x y) {w : Word} {c d : ℝ} (hw : Moves w c d) (n : ℕ)
    (hs : Lifts₂ s u) : Lifts₂ (applyWord x (repeatW w n) s) (Fast.jump y w n u) := by
  rw [extrapolate hw]
  have ht := h.run w hs
  have hv := h.run w ht
  have hn := GraphR.nat n
  have hc := (hn.mul (hn.sub GraphR.one)).mul GraphR.half
  rw [← div_eq_mul_inv] at hc
  exact (hs.add ((ht.sub hs).smul hn)).add (((hv.sub ht).sub (ht.sub hs)).smul hc)

lemma Tracks.scalar (h : Tracks x y) {i j : Label} {w : Word} {l : ℝ} {d : K}
    (hs : Lifts₂ (applyWord x w (Polygon.vertex 6 j,OrbitMark.read j x)) u)
    (hd : GraphR l⁻¹ d) : GraphR (Physical.scalar i j w l x) (endval y i u * d) := by
  rw [apply_velocity] at hs
  rw [Physical.scalar,div_eq_mul_inv]
  exact ((hs.1.sub (vertex i)).dotLift (hs.2.sub (h i))).mul hd

end Polygon.Hexagon.Graded.Fast

