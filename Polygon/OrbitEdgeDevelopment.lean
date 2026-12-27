import Polygon.OrbitEdgeWordPolynomial

/-! # Differentiating actual nested developments

Moving joining points are allowed. The derivative statement is stable
under composition and inversion of families of Euclidean isometries.
The inverse step compares the moving inverse image with its affine
first-order approximation by applying the forward isometry.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Module Filter Topology

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {A B : Segment V} {F G : ℝ → Plane ≃ᵢ Plane} {x : V}

structure Develops (x : V) (A : Segment V) (F : ℝ → Plane ≃ᵢ Plane) : Prop where
  base : ∀ p, F 0 p = p + A.v
  first : ∀ (p : ℝ → Plane) v, HasDerivAt p v 0 →
    HasDerivAt (fun t => F t (p t)) (v + A.α x • J (p 0) + A.w x) 0

theorem Develops.one (x : V) : Develops x 1 1 := by
  refine ⟨fun p => (add_zero p).symm,fun p v hp => ?_⟩
  change HasDerivAt p (v + (0:ℝ) • J (p 0) + 0) 0
  rw [zero_smul,add_zero,add_zero]
  exact hp

theorem Develops.mul (ha : Develops x A F) (hb : Develops x B G) :
    Develops x (A*B) (F*G) := by
  constructor
  · intro p
    change F 0 (G 0 p) = _
    rw [ha.base,hb.base,Segment.mul_v]
    abel
  · intro p v hp
    have h := ha.first _ _ (hb.first p v hp)
    rw [hb.base] at h
    rw [Segment.mul_α,Segment.mul_w]
    convert h using 1
    · rfl
    · rw [map_add]
      module

theorem Develops.inv (ha : Develops x A F) : Develops x A⁻¹ F⁻¹ := by
  have h₀ (p : Plane) : (F 0).symm p = p + A⁻¹.v := by
    apply (F 0).injective
    rw [IsometryEquiv.apply_symm_apply,ha.base,add_assoc,← Segment.mul_v,inv_mul_cancel]
    exact (add_zero p).symm
  refine ⟨h₀,fun p v hp => ?_⟩
  let q := (F 0).symm (p 0)
  let w := v + A⁻¹.α x • J (p 0) + A⁻¹.w x
  let P := fun t : ℝ => q + t • w
  have hp₀ : P 0 = q := by simp [P]
  have hp₁ : HasDerivAt P w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add q
  have hv : w + A.α x • J q + A.w x = v := by
    have h := congrArg Prod.snd (A.move_mul A⁻¹ x (p 0,v))
    rw [mul_inv_cancel] at h
    change v + (0:ℝ) • J (p 0) + 0 =
      w + A.α x • J (p 0 + A⁻¹.v) + A.w x at h
    rw [zero_smul,add_zero,add_zero,← h₀] at h
    exact h.symm
  have h := ha.first _ _ hp₁
  rw [hp₀,hv] at h
  have hd := hp.sub h
  rw [sub_self] at hd
  have he : F 0 (P 0) = p 0 := by rw [hp₀];exact (F 0).apply_symm_apply _
  change HasDerivAt (fun t => (F t).symm (p t)) w 0
  rw [hasDerivAt_iff_tendsto] at hd ⊢
  apply hd.congr'
  filter_upwards with t
  simp only [Pi.sub_apply,he,sub_self,smul_zero,sub_zero]
  rw [sub_sub,← dist_eq_norm_sub,← dist_eq_norm_sub,
    ← (F t).dist_eq ((F t).symm (p t)),IsometryEquiv.apply_symm_apply]

theorem Develops.zpow (ha : Develops x A F) (k : ℤ) : Develops x (A^k) (F^k) := by
  induction k using Int.inductionOn' (b:=0) with
  | zero => rw [zpow_zero,zpow_zero];exact Develops.one x
  | succ k _ ih => rw [zpow_add_one,zpow_add_one];exact ih.mul ha
  | pred k _ ih => rw [zpow_sub_one,zpow_sub_one];exact ih.mul ha.inv

namespace Word

variable (H : Segment V → ℝ → Plane ≃ᵢ Plane)

def compatible (x : V) : Word V → Prop
  | fixed A => Develops x A (H A)
  | join A B => compatible x A ∧ compatible x B
  | loops _ A => compatible x A

def travel (z : ℤ × ℤ) : Word V → ℝ → Plane ≃ᵢ Plane
  | fixed A => H A
  | join A B => travel z A * travel z B
  | loops m A => (travel z A)^(m.1*z.1 + m.2*z.2)

theorem develops (W : Word V) (hw : W.compatible H x) (z : ℤ × ℤ) :
    Develops x (W.eval (z.1,z.2)) (W.travel H z) := by
  rw [eval_wind]
  induction W with
  | fixed A => exact hw
  | join A B ha hb => exact (ha hw.1).mul (hb hw.2)
  | loops m A ha => exact (ha hw).zpow _

theorem length_square (W : Word V) (hw : W.compatible H x) (z : ℤ × ℤ)
    {p q : ℝ → Plane} {v w : Plane} (hp : HasDerivAt p v 0) (hq : HasDerivAt q w 0)
    (D' : V →ₗ[ℝ] Plane) (hd : w - v = D' x) :
    HasDerivAt (fun t => ‖W.travel H z t (q t) - p t‖^2)
      (2 * (W.eval (z.1,z.2)).numerator (q 0 - p 0) (q 0) D' x) 0 := by
  have hdv := W.develops H hw z
  have h := ((hdv.first _ _ hq).sub hp).norm_sq
  rw [Segment.numerator_apply,← hd]
  simp only [Pi.sub_apply,hdv.base] at h
  convert h using 1
  congr 2 <;> abel

end Word
end Closing
end OrbitMark
end Polygon
