import Polygon.OrbitHexPrimes
import Polygon.OrbitHexRows

/-! # Arithmetic checks of the proposed finite-field specialization

The checks concern the images of the generators. Well-definedness
on the entire coefficient ring is a separate part of a certificate.
-/
namespace Polygon
namespace Hexagon

lemma modulus_prime : Nat.Prime 10009 := by norm_num

local instance : Fact (Nat.Prime 10009) := ⟨modulus_prime⟩

theorem order_24 : orderOf (3107 : ZMod 10009) = 24 := by
  rw [orderOf_eq_iff (by decide : 0 < 24)]
  refine ⟨by decide,?_⟩
  have h : ∀ i : Fin 24, 0 < i.val → (3107 : ZMod 10009)^i.val ≠ 1 := by decide +kernel
  exact fun m hm => h ⟨m,hm⟩

theorem sqrt_three :
    (3107 : ZMod 10009)^2 + ((3107 : ZMod 10009)^2)⁻¹ = 6243 ∧
      (6243 : ZMod 10009)^2 = 3 := by
  have h : (3107 : ZMod 10009)^2 * (6243 - 3107^2) = 1 := by decide
  rw [inv_eq_of_mul_eq_one_right h,add_sub_cancel]
  exact ⟨rfl,by decide⟩

lemma root_val (i : Fin 14) : (rootsMod i : ZMod 10009).val = rootsMod i := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  have h := (roots_correct i).2.1
  omega

lemma root_ne (i : Fin 14) : (rootsMod i : ZMod 10009) ≠ 0 := by
  intro h
  have he := root_val i
  rw [h,ZMod.val_zero] at he
  exact (roots_correct i).1.ne he

theorem specialized (i : Fin 14) :
    (rootsMod i : ZMod 10009)^2 = (radicand (parameters i) : ZMod 10009) ∧
    ∀ y : ZMod 10009, y^2 = (radicand (parameters i) : ZMod 10009) → rootsMod i ≤ y.val := by
  have he : (rootsMod i : ZMod 10009)^2 = (radicand (parameters i) : ZMod 10009) := by
    apply ZMod.val_injective
    rw [← Nat.cast_pow,ZMod.val_natCast,ZMod.val_natCast]
    exact (roots_correct i).2.2
  refine ⟨he,fun y hy => ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans he.symm) with rfl | h
  · exact (root_val i).ge
  · letI : NeZero (rootsMod i : ZMod 10009) := ⟨root_ne i⟩
    rw [h,ZMod.val_neg_of_ne_zero,root_val]
    have h' := (roots_correct i).2.1
    omega

theorem trial_parameters (i : Fin 12) : parameters ⟨i.val+2,by omega⟩ = trials i := by
  fin_cases i <;> decide

end Hexagon
end Polygon
