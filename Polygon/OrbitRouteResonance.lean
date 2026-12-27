import Polygon.OrbitRouteTrace

/-! # No resonance of a proper subset with an equal time mesh

This is stronger than pairwise distinct visit lengths. Even a
nonempty proper subset cannot have total duration equal to a
multiple of a mesh step by a scalar from the ground field. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Set Filter Topology OrbitMark Unfolding
variable {n m : ℕ} [NeZero n] {A : Piece n → Prop}

theorem Selection.independent_length (h₅ : 5 ≤ n) (S : Selection n A (Fin m)) :
    LinearIndependent (ground n) S.length := by
  let f : Fin m → Radicals.Root (ground n) := fun i =>
    ⟨S.length i, (S.F i).root h₅ (S.a i)⟩
  apply Radicals.independent (a:=f)
  intro i j hij he
  exact S.dis hij ((Radicals.same_square_class (f i) (f j)).mp he)

theorem Order.independent_length (h₅ : 5 ≤ n) (S : Selection n A (Fin m))
    (O : Order n m (Fin m)) :
    LinearIndependent (ground n) (fun i => (O.legs h₅ S i).length 0) := by
  have he : (fun i => (O.legs h₅ S i).length 0) = S.length ∘ O.lab := by
    funext i
    exact (O.isCopy h₅ S i).length h₅
  rw [he]
  exact (S.independent_length h₅).comp _ O.lab.injective

lemma subset_aperiodic {K : Subfield ℝ} {L : Fin m → ℝ} (h : LinearIndependent K L)
    (s : Finset (Fin m)) (hs : s.Nonempty) (hd : ∃ j, j ∉ s) (d : K) :
    (∑ i ∈ s, L i) ≠ d.val * (∑ i, L i) := by
  intro he
  let c : Fin m → K := fun i => if i ∈ s then 1 else 0
  have hh : ∑ i, (c i-d) • L i = 0 := by
    rw [←sub_eq_zero] at he
    simp only [sub_smul,Finset.sum_sub_distrib,c,ite_smul,one_smul,zero_smul,
      ←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Subfield.smul_def,smul_eq_mul,←Finset.mul_sum]
    exact he
  have hc := Fintype.linearIndependent_iff.mp h _ hh
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := hd
  have he' := (sub_eq_zero.mp (hc i)).trans (sub_eq_zero.mp (hc j)).symm
  simp [c,hi,hj] at he'

lemma mesh_aperiodic {K : Subfield ℝ} {L : Fin m → ℝ} (h : LinearIndependent K L)
    {t : ℝ} {N : ℕ} (ht : (N:ℝ)*t+t = ∑ i, L i)
    (s : Finset (Fin m)) (hs : s.Nonempty) (hd : ∃ j, j ∉ s) (d : K) :
    (∑ i ∈ s, L i) ≠ d.val * t := by
  intro he
  apply subset_aperiodic h s hs hd (d/((N:K)+1))
  rw [he,←ht]
  change _ = d.val/((N:ℝ)+1)*_
  field_simp

end Polygon.Transfer.Shear
