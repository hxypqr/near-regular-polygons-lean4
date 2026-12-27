import Polygon.OrbitHexWaveSpatial
import Polygon.OrbitHexWaveBandTrace

/-! Exact expansion over words from a finite time subdivision with
a spatial partition of unity at each break. Both the times and
the spatial partitions may depend on h and the moving body. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Tail Transfer OrbitMark Finset

structure Step where
  dt : ℝ
  count : ℕ
  cuts : Cover count

def Paths : List Step → Type
  | [] => Unit
  | a :: l => Fin a.count × Paths l

@[implicit_reducible] def pathFinite : (l : List Step) → Fintype (Paths l)
  | [] => inferInstanceAs (Fintype Unit)
  | a :: l =>
    letI := pathFinite l
    inferInstanceAs (Fintype (Fin a.count × Paths l))

attribute [local instance] pathFinite

variable (K : Body)

def time : List Step → ℝ
  | [] => 0
  | a :: l => a.dt + time l

def follow : (l : List Step) → Paths l → Operators (Mass K)
  | [],_ => 1
  | a :: l,(j,p) => U K a.dt * ((a.cuts.mask j).op K * follow l p)

theorem contractions (l : List Step) (p : Paths l) : ‖follow K l p‖ ≤ 1 := by
  induction l with
  | nil =>
    change ‖(1 : Operators (Mass K))‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  | cons a l ih =>
    change Fin a.count × Paths l at p
    obtain ⟨i,q⟩ := p
    rw [follow]
    refine (norm_mul_le (U K a.dt) _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg ((a.cuts.mask i).op K * follow K l q)) (U_bound K a.dt)).trans ?_
    refine (norm_mul_le ((a.cuts.mask i).op K) _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg (follow K l q)) ((a.cuts.mask i).op_bound K)).trans (ih q)

theorem resolution (l : List Step) :
    ∑ p : Paths l, follow K l p = U K (time l) := by
  induction l with
  | nil =>
    change (∑ _ : Unit, (1 : Operators (Mass K))) = U K 0
    simp [initial]
  | cons a l ih =>
    change (∑ p : Fin a.count × Paths l, U K a.dt *
      ((a.cuts.mask p.1).op K * follow K l p.2)) = U K (a.dt + time l)
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,ih]
    rw [← sum_mul,a.cuts.sum,one_mul,group]

variable (C : Cutoff) {h : ℝ}

def word (h : ℝ) (l : List Step) (p : Paths l) :=
  bandTrace K C h (follow K l p)

theorem sum_words (hh : 0 < h) (l : List Step) :
    ∑ p : Paths l, word K C h l p = bandTrace K C h (U K (time l)) := by
  unfold word
  rw [← bandTrace_sum K C hh,resolution]

theorem raw_words {R : Body} (hn : 3 ≤ 6) (hR : Regular 6 R)
    {t : ℝ} (hh : 0 < h) (x : space 6) (l : List Step) (ht : time l = t) :
    raw hn hR C t h x = ∑ p : Paths l,
      word (OrbitFactor.body hn hR (h • x)) C h l p := by
  rw [sum_words _ _ hh,ht,physical_trace]

end Polygon.Hexagon.Packet.Spectral
