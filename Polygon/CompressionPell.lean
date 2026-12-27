import Mathlib

/-! # Uniform counting for the Pell equation in the isolation argument

A dyadic annulus and a fixed finite net in the complex disk suffice
for each embedding. If the codes of w and w' agree, every conjugate
of (w-w')v' has modulus less than one. The algebraic integer must then
vanish. This gives the logarithmic box count uniformly in the field,
without a finiteness theorem for integral points of varying fields.
-/

noncomputable section
namespace Polygon
namespace Compression

open NumberField

abbrev Disk := {z : ℂ // ‖z‖ ≤ 1}

private theorem net {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℕ, ∃ code : Disk → Fin H, ∀ x y, code x = code y → ‖x.val-y.val‖ < ε := by
  classical
  obtain ⟨s,_,hs,h⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0:ℂ) 1).totallyBounded (ε/2) (by positivity)
  letI := hs.fintype
  have hnet (x : Disk) : ∃ t : s, dist x.val t.val < ε/2 := by
    have hx : x.val ∈ Metric.closedBall (0:ℂ) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right]; exact x.property
    obtain ⟨t,ht,hb⟩ := Set.mem_iUnion₂.mp (h hx)
    exact ⟨⟨t,ht⟩,hb⟩
  choose f hf using hnet
  refine ⟨Fintype.card s,fun z => Fintype.equivFin s (f z),?_⟩
  intro x y hxy
  have heq : f x = f y := (Fintype.equivFin s).injective hxy
  have hx := hf x
  rw [heq] at hx
  rw [← dist_eq_norm]
  linarith [dist_triangle_right x.val y.val (f y).val,hf y]

abbrev Ball (M : ℝ) (m : ℕ) := {z : ℂ // ‖z‖ ≤ M*2^m}

private theorem codes (M : ℝ) (hm : 1 ≤ M) :
    ∃ H : ℕ, ∀ m : ℕ, ∃ code : Ball M m → Fin (2*m+1) × Fin H,
      ∀ (x y : Ball M m) (z : ℂ), ‖z‖ ≤ M*2^m → ‖y.val*z‖ ≤ M →
        code x = code y → ‖(x.val-y.val)*z‖ < 1 := by
  classical
  have hM := zero_lt_one.trans_le hm
  let R := 2*M^2
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨H,f,hf⟩ := net (show 0 < 1/R by positivity)
  refine ⟨H,fun m => ?_⟩
  let r := fun k : ℕ => M*2^k/2^m
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have last : r (2*m) = M*2^m := by
    unfold r
    rw [two_mul,pow_add]
    field_simp
  have hmax (x : Ball M m) : ‖x.val‖ ≤ r (2*m) := by rw [last]; exact x.property
  have hp (x : Ball M m) : ∃ k, ‖x.val‖ ≤ r k := ⟨2*m,hmax x⟩
  let i := fun x => Nat.find (hp x)
  have hi (x : Ball M m) : i x < 2*m+1 :=
    Nat.lt_succ_of_le (Nat.find_le (hmax x))
  let u := fun x : Ball M m => x.val/(r (i x):ℂ)
  have hu (x : Ball M m) : ‖u x‖ ≤ 1 := by
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hr _).le,div_le_one (hr _)]
    exact Nat.find_spec (hp x)
  refine ⟨fun x => (⟨i x,hi x⟩,f ⟨u x,hu x⟩),?_⟩
  intro x y z hz hy h
  have hij : i x = i y := congrArg Fin.val (congrArg Prod.fst h)
  have hu' : ‖u x - u y‖ < 1/R := hf _ _ (congrArg Prod.snd h)
  have hrz : r (i y)*‖z‖ ≤ R := by
    cases hk : i y with
    | zero =>
      refine (mul_le_mul_of_nonneg_left hz (hr _).le).trans ?_
      unfold r R
      rw [pow_zero,mul_one]
      field_simp
      nlinarith
    | succ k =>
      have hlt : r k < ‖y.val‖ :=
        lt_of_not_ge (Nat.find_min (hp y) (show k < i y by omega))
      rw [show r (k+1) = 2*r k by unfold r; rw [pow_succ]; ring]
      rw [norm_mul] at hy
      unfold R
      nlinarith [mul_le_mul_of_nonneg_right hlt.le (norm_nonneg z)]
  have huv : ‖u x-u y‖ = ‖x.val-y.val‖/r (i y) := by
    unfold u
    rw [hij,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (hr _).le]
  rw [norm_mul,← div_mul_cancel₀ ‖x.val-y.val‖ (hr (i y)).ne',← huv,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hrz (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ hR).mp hu')

/-- Data of one Pell family at cutoff 2^m. The extension, and the two
sequences of algebraic integers, may vary with the direction. -/
def Pell (d m : ℕ) (M : ℝ) (S : Finset ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), Module.finrank ℚ E ≤ d ∧
    ∃ (u v : S → E) (c : E), c ≠ 0 ∧ Function.Injective u ∧
      (∀ i, IsIntegral ℤ (u i) ∧ IsIntegral ℤ (v i) ∧ (u i)^2-(v i)^2 = c) ∧
      (∀ σ : E →+* ℂ, ‖σ c‖ ≤ M ∧ ∀ i, ‖σ (u i)‖ ≤ M*2^m)

/-- The box count has degree [E:ℚ] in the logarithmic cutoff m.
The multiplicative constant is independent of E and of the family. -/
theorem box_count (M : ℝ) (hm : 1 ≤ M) :
    ∃ H : ℕ, 0 < H ∧ ∀ d m : ℕ, ∀ S : Finset ℕ, Pell d m M S →
      S.card ≤ ((2*m+1)*H)^d := by
  classical
  have hM := zero_lt_one.trans_le hm
  obtain ⟨H,hcode⟩ := codes (3*M) (by linarith)
  refine ⟨H+1,by omega,?_⟩
  intro d m S hs
  obtain ⟨E,hE,hF,hD,u,v,c,hc,hi,hu,hb⟩ := hs
  let w := fun i => u i + v i
  let r := fun i => u i - v i
  have he (i) : w i*r i = c := by rw [← (hu i).2.2]; unfold w r;ring
  have hr (i) : r i ≠ 0 := fun h => hc (by rw [← he i,h,mul_zero])
  have hw (i) : w i ≠ 0 := fun h => hc (by rw [← he i,h,zero_mul])
  have hwb (σ : E →+* ℂ) (i) :
      ‖σ (w i)‖ ≤ 3*M*2^m ∧ ‖σ (r i)‖ ≤ 3*M*2^m := by
    have hc' : ‖σ c‖ ≤ M*2^m := (hb σ).1.trans
      (le_mul_of_one_le_right hM.le (one_le_pow₀ (by norm_num)))
    have hh : 1 ≤ M*2^m := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (by norm_num))
    have h' := (hb σ).2 i
    have hh' : σ (v i)^2 = σ (u i)^2 - σ c := by
      rw [← (hu i).2.2,map_sub,map_pow,map_pow,sub_sub_cancel]
    have hvsq := norm_sub_le (σ (u i)^2) (σ c)
    rw [← hh',norm_pow,norm_pow] at hvsq
    have hv : ‖σ (v i)‖ ≤ 2*(M*2^m) := by
      nlinarith only [hvsq,hc',hh, pow_le_pow_left₀ (norm_nonneg _) h' 2,
        norm_nonneg (σ (v i))]
    unfold w r
    rw [map_add,map_sub]
    exact ⟨(norm_add_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩
  obtain ⟨f,hf⟩ := hcode m
  let q := fun i (σ : E →+* ℂ) => f ⟨σ (w i),(hwb σ i).1⟩
  have hq : Function.Injective q := by
    intro i j h
    have hz : (w i-w j)*r j = 0 := by
      have hint : IsIntegral ℤ ((w i-w j)*r j) :=
        IsIntegral.mul (IsIntegral.sub ((hu i).1.add (hu i).2.1) ((hu j).1.add (hu j).2.1))
          ((hu j).1.sub (hu j).2.1)
      by_contra hne
      have hne' : (⟨(w i-w j)*r j,hint⟩ : 𝓞 E) ≠ 0 :=
        fun heq => hne (congrArg Subtype.val heq)
      obtain ⟨σ,hσ⟩ := NumberField.exists_conjugate_one_le_norm hne'
      change 1 ≤ ‖σ ((w i-w j)*r j)‖ at hσ
      rw [map_mul,map_sub] at hσ
      apply not_lt_of_ge hσ
      have hp : ‖σ (w j)*σ (r j)‖ ≤ 3*M := by
        rw [← map_mul,he]
        linarith [(hb σ).1]
      exact hf ⟨_,(hwb σ i).1⟩ ⟨_,(hwb σ j).1⟩ _ (hwb σ j).2 hp (congrFun h σ)
    have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (hr j))
    have h₂ := mul_left_cancel₀ (hw j) (show w j*r i = w j*r j by rw [← h₁,he, h₁,he])
    apply hi
    have h₃ : 2*(u i) = 2*(u j) := by
      rw [show 2*(u i) = w i+r i by unfold w r;ring,h₁,h₂]
      unfold w r
      ring
    exact mul_left_cancel₀ two_ne_zero h₃
  have heq := Fintype.card_le_of_injective q hq
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    NumberField.Embeddings.card] at heq
  exact heq.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _).trans
    (Nat.pow_le_pow_right (by positivity) hD))

end Compression
end Polygon
