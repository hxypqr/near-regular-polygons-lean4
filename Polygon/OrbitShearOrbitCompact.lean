import Polygon.OrbitShearOrbitFinite
import Polygon.OrbitShearOrbitSector

/-! # Local finiteness of the saturated atlas and its vertical classification -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Fan
open Real Set
variable {n i : ℕ} {a b x y : ℝ}

theorem bounded (hn : 5 ≤ n) (B : ℝ) :
    {v : ℝ × ℝ | Has n v.1 v.2 ∧ v.1^2+v.2^2 ≤ B}.Finite := by
  let read := fun (v : Fin n × (ℝ × ℝ)) =>
    (X n v.1.val v.2.1 v.2.2,Y n v.1.val v.2.1 v.2.2)
  have hh := (Set.finite_univ.prod (finite_pairs hn (B+1))).image read
  apply (hh.union (hh.image (fun v => (-v.1,-v.2)))).subset
  rintro ⟨x,y⟩ ⟨⟨i,hi,a,b,hp,hxy⟩,hB⟩
  change x^2 + y^2 ≤ B at hB
  change (x = _ ∧ y = _) ∨ (x = _ ∧ y = _) at hxy
  have e : X n i a b ^ 2 + Y n i a b ^ 2 ≤ B := by
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simpa using hB
  rw [sector_norm] at e
  obtain ⟨ha,hb⟩ := hp.gap hn
  letI : NeZero n := ⟨by omega⟩
  have hθ := OrbitMark.cos_half_pos (show 3 ≤ n by omega)
  have h0 := mul_nonneg (mul_nonneg hθ.le ha.nonneg) hb.nonneg
  have h1 : a+b ≤ B+1 := by nlinarith [sq_nonneg (a-1/2),sq_nonneg (b-1/2)]
  have he : (X n i a b,Y n i a b) ∈ read '' (univ ×ˢ
      {v : ℝ × ℝ | Pair n v.1 v.2 ∧ v.1+v.2 ≤ B+1}) :=
    ⟨(⟨i,hi⟩,(a,b)),⟨mem_univ _,hp,h1⟩,rfl⟩
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl he
  · exact Or.inr ⟨_,he,rfl⟩

lemma sin_pos_ray (hn : 5 ≤ n) (hi : 0 < i) (hi' : i < n) :
    0 < sin (i*(π/n)) := by
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact (mul_lt_mul_of_pos_right (by exact_mod_cast hi') pi_pos).trans_eq (mul_comm _ _)

theorem sector_vertical (hn : 5 ≤ n) (hi : i < n) (h : Pair n a b) (hx : X n i a b = 0) :
    Vertical n |Y n i a b| := by
  obtain ⟨ha,hb⟩ := h.gap hn
  have hθ := Unfolding.sin_pos (n:=n) (by omega)
  by_cases h₀ : i = 0
  · subst i
    rw [(sector_zero n a b).1] at hx
    have he := (mul_eq_zero.mp hx).resolve_left hθ.ne'
    rw [(sector_zero n a b).2,he,mul_zero,add_zero,abs_of_nonneg ha.nonneg]
    exact h.boundary hn he
  by_cases h₁ : i = n-1
  · subst i
    rw [(sector_last hn a b).1] at hx
    have he := (mul_eq_zero.mp hx).resolve_left hθ.ne'
    rw [(sector_last hn a b).2,he,mul_zero,add_zero,abs_neg,abs_of_nonneg hb.nonneg]
    exact (h.swap hn).boundary hn he
  have e := sin_pos_ray hn (by omega : 0 < i) hi
  have f := sin_pos_ray hn (by omega : 0 < i+1) (by omega)
  rw [Nat.cast_succ] at f
  rw [X] at hx
  have hz := add_eq_zero_iff_of_nonneg (mul_nonneg e.le ha.nonneg) (mul_nonneg f.le hb.nonneg) |>.mp hx
  have ha' := (mul_eq_zero.mp hz.1).resolve_left e.ne'
  have hb' := (mul_eq_zero.mp hz.2).resolve_left f.ne'
  simpa [Y,ha',hb'] using vertical_zero n

theorem Has.vertical (hn : 5 ≤ n) (h : Has n 0 y) (hy : 0 < y) : Vertical n y := by
  obtain ⟨i,hi,a,b,hp,hxy⟩ := h
  rw [← abs_of_pos hy]
  rcases hxy with ⟨hx,rfl⟩|⟨hx,rfl⟩
  · exact sector_vertical hn hi hp hx.symm
  · rw [abs_neg]
    exact sector_vertical hn hi hp (neg_eq_zero.mp hx.symm)

end Polygon.Transfer.Shear.Axis.Fan

