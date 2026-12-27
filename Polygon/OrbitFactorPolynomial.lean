import Polygon.OrbitReynolds

/-! # Polynomial invariants used by the companion matrices

The elementary symmetric coefficients are expressed as sums of Reynolds
averages indexed by nonempty subsets. Each such average separately lifts
to a polynomial in any generating list, with its constant term fixed.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Filter Topology Module Finset OrbitMetric

variable {V G ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] [Group G] [Fintype G]

def coords (p : ι → V → ℝ) (x : V) (i : ι) := p i x - p i 0

variable {p : ι → V → ℝ}

omit [InnerProductSpace ℝ V] [Fintype ι] in
theorem coords_zero : coords p 0 = 0 := funext fun _ => sub_self _

omit [Fintype ι] in
theorem coords_continuous [FiniteDimensional ℝ V] (hp : ∀ i, p i ∈ polys V) :
    Continuous (coords p) := by
  apply continuous_pi
  intro i
  apply Continuous.sub _ continuous_const
  have h := hp i
  generalize p i = f at h ⊢
  induction h using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨L,rfl⟩ := hx
    exact L.continuous_of_finiteDimensional
  | algebraMap _ => exact continuous_const
  | add _ _ _ _ hf hg => exact hf.add hg
  | mul _ _ _ _ hf hg => exact hf.mul hg

omit [InnerProductSpace ℝ V] in
theorem poly_factor {f : V → ℝ} (hf : f ∈ Algebra.adjoin ℝ (Set.range p)) :
    ∃ F : (ι → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧ ∀ x, F (coords p x) = f x := by
  induction hf using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    let a : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    refine ⟨fun y => a y + p i 0,(a.analyticAt 0).add analyticAt_const,fun x => ?_⟩
    exact sub_add_cancel _ _
  | algebraMap c => exact ⟨fun _ => c,analyticAt_const,fun _ => rfl⟩
  | add _ _ _ _ hi hj =>
    obtain ⟨F,hF,eF⟩ := hi
    obtain ⟨H,hH,eH⟩ := hj
    exact ⟨F+H,hF.add hH,fun x => congrArg₂ (·+·) (eF x) (eH x)⟩
  | mul _ _ _ _ hi hj =>
    obtain ⟨F,hF,eF⟩ := hi
    obtain ⟨H,hH,eH⟩ := hj
    exact ⟨F*H,hF.mul hH,fun x => congrArg₂ (·*·) (eF x) (eH x)⟩

variable (ρ : G →* (V →ₗ[ℝ] V))

def elementary (L : Dual ℝ V) (s : Finset G) (x : V) : ℝ :=
  ∑ a : G, ∏ g ∈ s, L (ρ g (ρ a x))

theorem elementary_poly (L : Dual ℝ V) (s : Finset G) : elementary ρ L s ∈ polys V := by
  let q := fun (a g : G) => (L.comp (ρ g)).comp (ρ a)
  have h : (∑ a : G, ∏ g ∈ s, (⇑(q a g) : V → ℝ)) ∈ polys V :=
    (polys V).sum_mem fun a _ => (polys V).prod_mem fun g _ =>
      Algebra.subset_adjoin (Set.mem_range_self (q a g))
  convert h using 1
  ext
  simp only [elementary,Finset.sum_apply,Finset.prod_apply]
  rfl

theorem elementary_inv (L : Dual ℝ V) (s : Finset G) (g : G) (x : V) :
    elementary ρ L s (ρ g x) = elementary ρ L s x :=
  transfer_inv ρ (fun y => ∏ a ∈ s, L (ρ a y)) g x

open scoped Classical in
def pieces (G : Type) [Fintype G] : Finset (Finset G) := (univ : Finset G).powerset.erase ∅

omit [Group G] in
open scoped Classical in
theorem piece_nonempty {s : Finset G} (hs : s ∈ pieces G) : s.Nonempty :=
  nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1

def depth (s : Finset G) : Fin (Fintype.card G) :=
  if h : s.Nonempty then ⟨Fintype.card G - s.card, Nat.sub_lt Fintype.card_pos
    (card_pos.mpr h)⟩ else 0

theorem characteristic (L : Dual ℝ V) (x : V) :
    (L x)^(Fintype.card G) =
      ∑ s ∈ pieces G, (-((-1:ℝ)^s.card) / Fintype.card G * elementary ρ L s x) *
        (L x)^(depth s).val := by
  classical
  have hz (a : G) : ∏ g : G, (L x - L (ρ g (ρ a x))) = 0 :=
    prod_eq_zero (mem_univ a⁻¹) (by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,
      map_one,Module.End.one_apply,sub_self])
  have hs : ∑ s ∈ univ.powerset, (-1:ℝ)^s.card * elementary ρ L s x *
      (L x)^(Fintype.card G - s.card) = 0 := by
    simp only [elementary,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    rw [← hz a,prod_sub (fun _ => L x) (fun g => L (ρ g (ρ a x)))]
    apply sum_congr rfl
    intro s _
    rw [prod_const,card_sdiff_of_subset (subset_univ s),card_univ]
    ring
  rw [← add_sum_erase _ _ (show (∅ : Finset G) ∈ univ.powerset by simp)] at hs
  have h₀ : elementary ρ L ∅ x = Fintype.card G := by simp [elementary]
  rw [h₀,card_empty,pow_zero,one_mul,Nat.sub_zero] at hs
  have hG : (Fintype.card G:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hG
  rw [eq_neg_of_add_eq_zero_left hs,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro s h
  rw [depth,dif_pos (piece_nonempty h)]
  dsimp only
  field_simp

variable {ρ}

theorem lift_characteristic (hp : Generates ρ p) (L : Dual ℝ V) :
    ∃ c : Finset G → (ι → ℝ) → ℝ, (∀ s, AnalyticAt ℝ (c s) 0) ∧
      (∀ s ∈ pieces G, c s 0 = 0) ∧ ∀ x, (L x)^(Fintype.card G) =
        ∑ s ∈ pieces G, c s (coords p x) * (L x)^(depth s).val := by
  choose Q hQ eqQ using fun s =>
    poly_factor (hp.2 _ (elementary_poly ρ L s) (elementary_inv ρ L s))
  refine ⟨fun s y => -((-1:ℝ)^s.card) / Fintype.card G * Q s y,
    fun s => analyticAt_const.mul (hQ s),?_,?_⟩
  · intro s hs
    dsimp only
    have he := eqQ s 0
    rw [coords_zero] at he
    rw [he,mul_eq_zero]
    right
    apply sum_eq_zero
    intro a _
    obtain ⟨g,hg⟩ := piece_nonempty hs
    apply prod_eq_zero hg
    simp
  · intro x
    dsimp only
    rw [characteristic ρ L x]
    exact sum_congr rfl fun s _ => by rw [eqQ]

end OrbitFactor
end Polygon
