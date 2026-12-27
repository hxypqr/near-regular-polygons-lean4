import Polygon.HeatGermMinimal

/-! # Powers of the augmentation ideal of invariant polynomials

The generators provide a description of the intrinsic subspaces by minimum
word length. They are absent from the definition of the augmentation ideal.
-/

noncomputable section
namespace Polygon.HeatSample
open Filter Topology OrbitMark OrbitFactor OrbitMetric

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

/-- Invariant polynomials on the marked slice with zero constant term. -/
def augmentation (n : ℕ) [NeZero n] : Submodule ℝ (space n → ℝ) where
  carrier := {f | f ∈ polys ↥(space n) ∧
    (∀ g x, f (action n g x) = f x) ∧ f 0 = 0}
  zero_mem' := ⟨(polys _).zero_mem,fun _ _ => rfl,rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hi,hz⟩ ⟨hg,hj,hy⟩
    exact ⟨(polys _).add_mem hf hg,fun a x => by simp only [Pi.add_apply,hi,hj],
      by simp only [Pi.add_apply,hz,hy,add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf,hi,hz⟩
    exact ⟨(polys _).smul_mem hf c,fun a x => by simp only [Pi.smul_apply,hi],
      by simp only [Pi.smul_apply,hz,smul_zero]⟩

/-- Products with at least d centered factors. -/
def words (A : Invariants n ι) (d : ℕ) : Submodule ℝ (space n → ℝ) :=
  Submodule.span ℝ {f | ∃ m : ℕ, d ≤ m ∧
    ∃ u : Fin m → ι, f = fun x => ∏ i, coords A.p x (u i)}

theorem words_mul (A : Invariants n ι) {a b : ℕ} :
    words A a * words A b ≤ words A (a+b) := by
  refine Submodule.mul_le.mpr ?_
  intro f hf g hg
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul]; exact (words _ _).zero_mem
  | add f g _ _ h k => rw [add_mul]; exact (words _ _).add_mem h k
  | smul c f _ h => rw [smul_mul_assoc]; exact (words _ _).smul_mem c h
  | mem f hf =>
    obtain ⟨m,hm,u,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | zero => rw [mul_zero]; exact (words _ _).zero_mem
    | add f g _ _ h k => rw [mul_add]; exact (words _ _).add_mem h k
    | smul c f _ h => rw [mul_smul_comm]; exact (words _ _).smul_mem c h
    | mem g hg =>
      obtain ⟨k,hk,v,rfl⟩ := hg
      refine Submodule.subset_span ⟨m+k,Nat.add_le_add hm hk,Fin.append u v,?_⟩
      ext x
      simp only [Pi.mul_apply,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

theorem coord_word (A : Invariants n ι) (i : ι) :
    (fun x => coords A.p x i) ∈ words A 1 :=
  Submodule.subset_span ⟨1,le_rfl,fun _ => i,by simp only [Fin.prod_univ_one]⟩

theorem centered_words (A : Invariants n ι) {f : space n → ℝ}
    (hf : f ∈ Algebra.adjoin ℝ (Set.range A.p)) :
    (fun x => f x - f 0) ∈ words A 1 := by
  induction hf using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact coord_word A i
  | algebraMap c =>
    change (fun _ => c-c) ∈ words A 1
    rw [sub_self]
    exact (words _ _).zero_mem
  | add f g _ _ h k =>
    convert (words A 1).add_mem h k using 1
    ext x
    simp only [Pi.add_apply]; ring
  | mul f g _ _ h k =>
    have he : words A (1+1) ≤ words A 1 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,hm,u,rfl⟩
      exact Submodule.subset_span ⟨m,by omega,u,rfl⟩
    have hp := he (words_mul A (Submodule.mul_mem_mul h k))
    convert (words A 1).add_mem hp ((words A 1).add_mem
      ((words A 1).smul_mem (g 0) h) ((words A 1).smul_mem (f 0) k)) using 1
    ext x
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem words_one (A : Invariants n ι) : words A 1 = augmentation n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,u,rfl⟩
    refine ⟨?_,fun g x => ?_,?_⟩
    · have hp (i : Fin m) : (fun x => coords A.p x (u i)) ∈ polys ↥(space n) :=
        (polys _).sub_mem (A.generates.1 _) ((polys _).algebraMap_mem _)
      have h := (polys _).prod_mem (t:=Finset.univ) (fun i _ => hp i)
      rw [show (fun x => ∏ i : Fin m, coords A.p x (u i)) =
        ∏ i : Fin m, (fun x => coords A.p x (u i)) from
          by ext x; rw [Finset.prod_apply]]
      exact h
    · simp only [coords,A.invariant]
    · exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,hm⟩ : Fin m)) (sub_self _)
  intro f hf
  obtain ⟨hp,hi,hz⟩ := hf
  simpa only [hz,sub_zero] using centered_words A (A.generates.2 f hp hi)

theorem words_two (A : Invariants n ι) :
    words A 2 = augmentation n * augmentation n := by
  rw [←words_one A]
  refine le_antisymm ?_ (words_mul A (a:=1) (b:=1))
  apply Submodule.span_le.mpr
  rintro _ ⟨_ | m,hm,u,rfl⟩
  · omega
  have hp : (fun x => ∏ i : Fin m, coords A.p x (u i.succ)) ∈ words A 1 :=
    Submodule.subset_span ⟨m,by omega,fun i => u i.succ,rfl⟩
  simp only [Fin.prod_univ_succ]
  exact Submodule.mul_mem_mul (coord_word A (u 0)) hp

end Polygon.HeatSample
