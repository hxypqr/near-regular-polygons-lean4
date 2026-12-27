import Polygon.OrbitHexPhysicalDistinct
import Polygon.OrbitHexRadical

/-! Isolation of the three lengths, including vertex-free periods and
the exclusion of a geometric merger, for each of the twelve samples. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Physical Concrete Transfer Finset

def segment (j : Fin 12) : Fin 3 → ℝ :=
  ![√(radicand 17),√(radicand 24),√3 * √(radicand (trials j))]

def letters (j : Fin 12) : Fin 3 → Finset Idx :=
  ![{axis 0},{axis 1},{some none,axis (index j)}]

lemma letters_inj (j : Fin 12) : Function.Injective (letters j) := by
  have h : ∀ i k, letters j i = letters j k → i = k := by
    fin_cases j <;> decide
  exact fun _ _ => h _ _

lemma segment_word (j : Fin 12) (i : Fin 3) :
    segment j i = Radical.word prime (letters j i) := by
  fin_cases i <;> simp [segment,letters,Radical.word,axis,prime,index,trial_parameters,
    show parameters 0 = 17 by decide,show parameters 1 = 24 by decide]

lemma segment_root (j : Fin 12) (i : Fin 3) :
    0 < segment j i ∧ segment j i ^ 2 ∈ Radical.base := by
  rw [segment_word]
  exact (Radical.root prime primes (letters j i)).property

lemma segment_classes (j : Fin 12) :
    Pairwise fun i k => ¬ ∃ c : Radical.base, segment j i ^ 2 = segment j k ^ 2 * (c.val)^2 := by
  have hw : LinearIndependent Radical.base (segment j) := by
    have he : segment j = Radical.word prime ∘ letters j := funext (segment_word j)
    rw [he]
    exact (Radical.independent prime primes Concrete.distinct).comp _ (letters_inj j)
  intro i k hik h
  obtain ⟨c,hc⟩ := h
  rw [← mul_pow] at hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with he|he
  · exact hik (hw.eq_of_smul_apply_eq_smul_apply 1 c i k one_ne_zero (by
      rw [one_smul,Subfield.smul_def,smul_eq_mul,mul_comm]; exact he))
  · exact hik (hw.eq_of_smul_apply_eq_smul_apply 1 (-c) i k one_ne_zero (by
      rw [one_smul,neg_smul,Subfield.smul_def,smul_eq_mul,mul_comm]; exact he))

lemma segment_sum (j : Fin 12) : (∑ i, segment j i) = baseLength (trials j) := by
  simp [Fin.sum_univ_succ,segment,baseLength,add_assoc]

theorem forced {ι : Type} [Fintype ι] (j : Fin 12) (t : ι → ℝ)
    (hr : ∀ i, 0 < t i ∧ (t i)^2 ∈ Radical.base)
    (hs : ∑ i, t i = baseLength (trials j)) (hc : Fintype.card ι ≤ 3) :
    Fintype.card ι = 3 ∧ (∃! e : Fin 3 ≃ ι, ∀ i, t (e i) = segment j i) ∧
      Function.Injective t ∧ Pairwise fun i k => (t i + t k)^2 ∉ Radical.base := by
  simpa only [Fintype.card_fin] using Radicals.label_forcing Radical.base (segment j) t
    (segment_root j) hr (segment_classes j) ((segment_sum j).trans hs.symm)
    (by simpa only [Fintype.card_fin] using hc)

theorem no_period (j : Fin 12) : (baseLength (trials j))^2 ∉ Radical.base := by
  intro h
  have hz := forced j (fun _ : Unit => baseLength (trials j))
    (fun _ => ⟨(family (trials_pos j)).pos,h⟩) (by simp) (by simp)
  simpa using hz.1

def Lattice (p : Plane) := ∃ a b : ℤ, p = lat a b

lemma Lattice.sub {p q : Plane} (hp : Lattice p) (hq : Lattice q) : Lattice (p-q) := by
  obtain ⟨a,b,rfl⟩ := hp
  obtain ⟨c,d,rfl⟩ := hq
  exact ⟨a-c,b-d,by rw [lat_sub];push_cast;rfl⟩

lemma Lattice.sq {p : Plane} (hp : Lattice p) : ‖p‖ ^ 2 ∈ Radical.base := by
  obtain ⟨a,b,rfl⟩ := hp
  rw [lat_sq]
  exact Radical.base.add_mem (Radical.base.add_mem (Radical.base.pow_mem
    (Radical.base.intCast_mem a) _) (Radical.base.mul_mem
    (Radical.base.intCast_mem a) (Radical.base.intCast_mem b)))
      (Radical.base.pow_mem (Radical.base.intCast_mem b) _)

lemma vertex_mem (i : Label) : Lattice (vertex 6 i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by fin_cases i <;> decide)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,0,by simpa using v0⟩
  · exact ⟨0,1,by simpa using v1⟩
  · exact ⟨-1,1,by simpa using v2⟩
  · exact ⟨-1,0,by simpa using v3⟩
  · exact ⟨0,-1,by simpa using v4⟩
  · exact ⟨1,-1,by simpa using v5⟩

lemma Lattice.reflect {p : Plane} (hp : Lattice p) (i : Label) : Lattice (fire i p) := by
  obtain ⟨a,b,rfl⟩ := hp
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by fin_cases i <;> decide)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1-b,1-a,by rw [f0];push_cast;rfl⟩
  · exact ⟨a+b-1,2-b,by rw [f1];push_cast;rfl⟩
  · exact ⟨-2-a,1+a+b,by rw [f2];push_cast;rfl⟩
  · exact ⟨-1-b,-1-a,by rw [f3];push_cast;rfl⟩
  · exact ⟨1+a+b,-2-b,by rw [f4];push_cast;rfl⟩
  · exact ⟨2-a,-1+a+b,by rw [f5];push_cast;rfl⟩

theorem outgoing_mem (p : Leg 6) : Lattice (outgoing p) := by
  have hw (w : Word) : Lattice (run w (vertex 6 p.finish)) := by
    induction w with
    | nil => exact vertex_mem _
    | cons i w ih => exact ih.reflect _
  rw [outgoing,unfolded_eq,point_zero]
  exact (hw p.word).sub (vertex_mem _)

theorem legs_forced {ι : Type} [Fintype ι] (j : Fin 12) (t : ι → Leg 6)
    (hs : ∑ i, (t i).length 0 = baseLength (trials j)) (hc : Fintype.card ι ≤ 3) :
    Fintype.card ι = 3 ∧ (∃! e : Fin 3 ≃ ι, ∀ i, (t (e i)).length 0 = segment j i) ∧
      Function.Injective (fun i => (t i).length 0) ∧ Pairwise fun i k =>
        ((t i).length 0 + (t k).length 0)^2 ∉ Radical.base :=
  forced j _ (fun i => ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (t i).nonzero),
    (outgoing_mem _).sq⟩) hs hc

end Polygon.Hexagon.Packet
