import Polygon.OrbitDegreeTransfer

/-! # The real invariant algebra from low-degree rotation weights -/

noncomputable section
namespace Polygon
namespace Dihedral
open Finset DihedralGroup OrbitMetric

variable {I V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} [NeZero n] (ρ : DihedralGroup n →* (V →ₗ[ℝ] V))

def total (f : V → ℂ) (x : V) : ℂ := ∑ g, f (ρ g x)

def splitGroup (n : ℕ) : (ZMod n ⊕ ZMod n) ≃ DihedralGroup n where
  toFun := Sum.elim r sr
  invFun g := match g with
    | r a => Sum.inl a
    | sr a => Sum.inr a
  left_inv z := by cases z <;> rfl
  right_inv g := by cases g <;> rfl

theorem split_sum (f : V → ℂ) (x : V) :
    total ρ f x = (∑ a : ZMod n, f (ρ (r a) x)) +
      ∑ a : ZMod n, f (ρ (r a) (ρ (sr 0) x)) := by
  unfold total
  rw [← Equiv.sum_comp (splitGroup n) (fun g => f (ρ g x)),Fintype.sum_sum_type]
  refine congrArg ((∑ a : ZMod n, f (ρ (r a) x)) + ·) ?_
  refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun a => ?_)
  change f (ρ (sr a) x) = f (ρ (r (-a)) (ρ (sr 0) x))
  rw [← Module.End.mul_apply,← map_mul,r_mul_sr,zero_sub,neg_neg]

theorem char_prod (w : I → ZMod n) (s : Finset I) (a : ZMod n) :
    (∏ i ∈ s, ZMod.stdAddChar (w i * a)) =
      ZMod.stdAddChar (a * ∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,ih,sum_insert hi,mul_add,AddChar.map_add_eq_mul,mul_comm (w i)]

theorem mon_cyclic {L : I → Form V} {w : I → ZMod n}
    (h : ∀ i, Cyclic ρ (w i) (L i)) (s : Finset I) (a : ZMod n) (x : V) :
    mon L s (ρ (r a) x) = ZMod.stdAddChar (a * ∑ i ∈ s, w i) * mon L s x := by
  unfold mon
  simp only [fun i => h i a x,prod_mul_distrib,char_prod]

theorem total_mon {L : I → Form V} {w : I → ZMod n}
    (h : ∀ i, Cyclic ρ (w i) (L i)) (s : Finset I) :
    total ρ (mon L s) =
      (if ∑ i ∈ s, w i = 0 then (n:ℝ) else 0) • pair ρ L s := by
  funext x
  rw [split_sum]
  simp only [mon_cyclic ρ h,← sum_mul,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n),ZMod.card,Pi.smul_apply,pair]
  split <;> simp [Complex.real_smul]

variable (S : Subalgebra ℝ (V → ℝ))

theorem low (hp : ∀ k ≤ n, ∀ L, packet ρ k L ∈ S)
    (s : Finset I) (w : I → ZMod n) (L : I → Form V)
    (hs : s.card ≤ n) (h : ∀ i, Cyclic ρ (w i) (L i))
    (hz : ∑ i ∈ s, w i = 0) : pair ρ L s ∈ extend S := by
  have hd := product_degree L s
  have hm : total ρ (mon L s) ∈ extend S := by
    have h₁ := packet_controls ρ S (fun k hk => hp k (hk.trans hs)) hd.1
    have h₂ := packet_controls ρ S (fun k hk => hp k (hk.trans hs)) hd.2
    constructor
    · simp only [total,mon,Complex.re_sum]
      exact h₁
    · simp only [total,mon,Complex.im_sum]
      exact h₂
  rw [total_mon ρ h,if_pos hz] at hm
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simpa only [inv_smul_smul₀ hn] using (extend S).smul_mem hm (n:ℝ)⁻¹

theorem total_mem [DecidableEq I] (hf : Fixed ρ)
    (hp : ∀ k ≤ n, ∀ L, packet ρ k L ∈ S) {L : I → Form V} {w : I → ZMod n}
    (h : ∀ i, Cyclic ρ (w i) (L i)) (s : Finset I) : total ρ (mon L s) ∈ extend S := by
  rw [total_mon ρ h]
  split
  · rename_i hz
    exact (extend S).smul_mem (induction ρ S hf (low ρ S hp) h hz) _
  · rw [zero_smul]
    exact (extend S).zero_mem

theorem all_powers (hf : Fixed ρ) (hp : ∀ k ≤ n, ∀ L, packet ρ k L ∈ S)
    (d : ℕ) (L : Module.Dual ℝ V) : packet ρ d L ∈ S := by
  let M := fun u : Fin d → ZMod n => fun i => component ρ L (u i)
  have hm : (∑ u, total ρ (mon (M u) univ)) ∈ extend S :=
    (extend S).sum_mem fun u _ => total_mem ρ S hf hp
      (w:=u) (L:=M u) (fun i => component_cyclic ρ L (u i)) _
  have he (x : V) : (∑ u, total ρ (mon (M u) univ)) x = (packet ρ d L x : ℂ) := by
    rw [Finset.sum_apply,packet_apply,Complex.ofReal_sum]
    simp only [total]
    rw [sum_comm]
    refine sum_congr rfl (fun g _ => ?_)
    unfold mon M
    rw [← Fintype.prod_sum (κ:=fun _ => ZMod n)
      (fun _ w => component ρ L w (ρ g x))]
    simp only [component_sum,prod_const,card_univ,Fintype.card_fin,Complex.ofReal_pow]
  have hr : (fun x => ((∑ u, total ρ (mon (M u) univ)) x).re) ∈ S := hm.1
  simpa only [he,Complex.ofReal_re] using hr

/-- Generation in degrees at most n for the dihedral action whose
cyclic fixed vectors are fixed by a reflection. -/
theorem generated (hf : Fixed ρ) (hp : ∀ k ≤ n, ∀ L, packet ρ k L ∈ S)
    {f : V → ℝ} (h : f ∈ polys V) (hi : ∀ g x, f (ρ g x) = f x) : f ∈ S :=
  invariant_generated ρ S (fun k _ => all_powers ρ S hf hp k) h hi

end Dihedral
end Polygon
