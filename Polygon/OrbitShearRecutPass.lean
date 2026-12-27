import Polygon.OrbitShearRecutSegment

/-! # Local straight and once-reflected passages

An elementary passage is certified only by membership and supporting
side inequalities at its endpoints and, if present, at a single wall
hit. The passage can be concatenated through an interior vertical
chord or through an actual vertical edge. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Transfer.Ray Set OrbitMark
variable {n : ℕ} [NeZero n] {K : Body} {p q v w z : Plane} {t s : ℝ} {l : List (Fin n)}

lemma free_of_clear (H : Arena (0 : space n) K) (hp : p ∈ K.pts) (ht : 0 < t)
    (he : line p v t ∈ K.pts) (hc : clear (0 : space n) p (line p v t)) :
    Free K p v t := by
  refine ⟨ht,?_⟩
  intro r hr
  have hu := H.open_interval hp he hc
    (show r/t ∈ Ioo (0:ℝ) 1 from ⟨div_pos hr.1 ht,(div_lt_one ht).mpr hr.2⟩)
  have hi : (1-r/t) • p + (r/t) • line p v t = line p v r := by
    rw [line,line,smul_add,smul_smul,div_mul_cancel₀ _ ht.ne']
    module
  rwa [hi] at hu

def Exit (n : ℕ) [NeZero n] (K : Body) (R : Plane → Plane → Prop) (q w : Plane) : Prop :=
  (q ∈ interior K.pts ∧ R q w) ∨ ∃ i : Fin n, q ∈ edge 0 i ∧ R q (reflect 0 i w)

def Terminal (n : ℕ) [NeZero n] (q _ : Plane) : Prop := ∃ i : Fin n, q = point i 0

def Run (n : ℕ) [NeZero n] (K : Body) (p v : Plane) (t : ℝ)
    (R : Plane → Plane → Prop) :=
  0 < t ∧ p ∈ K.pts ∧ line p v t ∈ K.pts ∧ clear (0 : space n) p (line p v t) ∧ R (line p v t) v

def Passage (n : ℕ) [NeZero n] (K : Body) (p v : Plane) (t : ℝ)
    (R : Plane → Plane → Prop) : Prop :=
  Run n K p v t R ∨ ∃ (s : ℝ) (i : Fin n), Run n K p v s (fun q _ => q ∈ edge 0 i) ∧
    Run n K (line p v s) (reflect 0 i v) (t-s) R

variable {R : Plane → Plane → Prop}

lemma Run.free (H : Arena (0 : space n) K) (h : Run n K p v t R) : Free K p v t :=
  free_of_clear H h.2.1 h.1 h.2.2.1 h.2.2.2.1

lemma Run.prepend (H : Arena (0 : space n) K) (h : Run n K p v t (Exit n K R))
    (k : ∀ q w, R q w → ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) q w s l) :
    ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) p v (t+s) l := by
  have hf := h.free H
  have hs : ∃ q w, Stretch n K p v t q w ∧ R q w := by
    rcases h.2.2.2.2 with ⟨hi,hr⟩|⟨i,hi,hr⟩
    · exact ⟨_,_,.through hf hi,hr⟩
    · exact ⟨_,_,.bounce i hf hi,hr⟩
  obtain ⟨q,w,hq,hr⟩ := hs
  obtain ⟨j,l,hl⟩ := k q w hr
  exact ⟨j,hq.prepend H hl⟩

lemma Run.finish (H : Arena (0 : space n) K) (h : Run n K p v t (Terminal n)) :
    ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) p v t l := by
  obtain ⟨j,hj⟩ := h.2.2.2.2
  have hf := h.free H
  exact ⟨j,[],.stop ⟨hf.1,hf.2,by rw [hj];exact H.vertex_frontier _⟩ hj (H.vertex _)⟩

lemma Run.hit (H : Arena (0 : space n) K) {i : Fin n}
    (h : Run n K p v t (fun q _ => q ∈ edge 0 i))
    (k : ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) (line p v t) (reflect 0 i v) (s-t) l) :
    ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) p v s l := by
  obtain ⟨j,l,hl⟩ := k
  have hf := h.free H
  have hi := h.2.2.2.2
  exact ⟨j,i :: l,.step ⟨hf.1,hf.2,H.edge_mem hi⟩ hi hl⟩

lemma Passage.prepend (H : Arena (0 : space n) K) (h : Passage n K p v t (Exit n K R))
    (k : ∀ q w, R q w → ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) q w s l) :
    ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) p v (t+s) l := by
  rcases h with h|⟨r,i,ha,hb⟩
  · exact h.prepend H k
  apply ha.hit H
  rw [show t+s-r = t-r+s by ring]
  exact hb.prepend H k

lemma Passage.finish (H : Arena (0 : space n) K) (h : Passage n K p v t (Terminal n)) :
    ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) p v t l := by
  rcases h with h|⟨r,i,ha,hb⟩
  · exact h.finish H
  exact ha.hit H (hb.finish H)

end Polygon.Transfer.Shear.Billiard

