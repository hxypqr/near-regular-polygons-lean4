import Polygon.OrbitMetricProduct
import Polygon.WavePolynomial

/-! # A finite generation criterion by Reynolds powers

For a group of order N, testing orbit sums of powers up to degree N
suffices. Polarization reduces products to powers. The monic product
over the orbit gives a recurrence in higher degrees whose coefficients
can themselves be averaged. Only finitely many linear forms are needed,
by interpolation on a simplex in the dual space.
-/

noncomputable section
namespace Polygon
namespace OrbitMetric
open Finset Module

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]
variable (ρ : G →* (V →ₗ[ℝ] V))

def transfer : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f := fun x => ∑ g, f (ρ g x)
  map_add' f g := by ext x; simp [sum_add_distrib]
  map_smul' r f := by ext x; simp [mul_sum]

theorem transfer_apply (f : V → ℝ) (x : V) :
    transfer ρ f x = ∑ g : G, f (ρ g x) := rfl

theorem transfer_inv (f : V → ℝ) (a : G) (x : V) :
    transfer ρ f (ρ a x) = transfer ρ f x := by
  have h : ∑ g : G, f (ρ (g*a) x) = ∑ g : G, f (ρ g x) :=
    Equiv.sum_comp (Equiv.mulRight a) (fun g => f (ρ g x))
  simpa only [transfer_apply,map_mul,Module.End.mul_apply] using h

theorem transfer_const {f : V → ℝ} (hi : ∀ g x, f (ρ g x) = f x) :
    transfer ρ f = (Fintype.card G : ℝ) • f := by
  funext x
  simp only [transfer_apply,hi,sum_const,card_univ,nsmul_eq_mul,Pi.smul_apply,smul_eq_mul]

theorem transfer_factor {f : V → ℝ} (hi : ∀ g x, f (ρ g x) = f x) (u : V → ℝ) :
    transfer ρ (f * u) = f * transfer ρ u := by
  funext x
  simp only [transfer_apply,Pi.mul_apply,hi,mul_sum]

def packet (d : ℕ) (L : Dual ℝ V) := transfer ρ (Wave.power d L)

theorem packet_apply (d : ℕ) (L : Dual ℝ V) (x : V) :
    packet ρ d L x = ∑ g : G, (L (ρ g x))^d := rfl

theorem packet_inv (d : ℕ) (L : Dual ℝ V) (g : G) (x : V) :
    packet ρ d L (ρ g x) = packet ρ d L x := transfer_inv ρ _ _ _

variable (S : Subalgebra ℝ (V → ℝ))

theorem packet_controls {d : ℕ} (h : ∀ k ≤ d, ∀ L, packet ρ k L ∈ S)
    {f : V → ℝ} (hf : Grid.Degree d f) : transfer ρ f ∈ S := by
  by_contra hn
  obtain ⟨Λ,hΛ,hker⟩ := Submodule.exists_le_ker_of_notMem
    (show transfer ρ f ∉ S.toSubmodule from hn)
  apply hΛ
  exact Wave.powers_detect hf (Λ.comp (transfer ρ)) (fun k hk L =>
    hker (show packet ρ k L ∈ S.toSubmodule from h k hk L))

private theorem increase {m d : ℕ} (h : m ≤ d) {f : V → ℝ} (hf : Grid.Degree m f) :
    Grid.Degree d f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.increase

private theorem mul_degree {m d : ℕ} {f u : V → ℝ}
    (hf : Grid.Degree m f) (hu : Grid.Degree d u) :
    Grid.Degree (d+m) (fun x => f x * u x) := by
  induction hf with
  | const b c => exact increase (by omega : d ≤ d+b) (.scale c hu)
  | add _ _ ih jh =>
    simp_rw [add_mul]
    exact .add ih jh
  | scale c _ ih =>
    simp_rw [mul_assoc]
    exact .scale c ih
  | mul L _ ih =>
    simp_rw [mul_assoc]
    exact .mul L ih

theorem polynomial_degree {f : V → ℝ} (hf : f ∈ polys V) :
    ∃ d, Grid.Degree d f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨L,rfl⟩ := hx
    have he : (⇑L : V → ℝ) = Wave.power 1 L := by funext x; simp [Wave.power]
    refine ⟨1,?_⟩
    change Grid.Degree 1 (⇑L : V → ℝ)
    rw [he]
    exact Wave.power_degree 1 L
  | algebraMap r => exact ⟨0,.const _ _⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨d,hd⟩ := jh
    exact ⟨max m d,.add (increase (le_max_left _ _) hm) (increase (le_max_right _ _) hd)⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨d,hd⟩ := jh
    exact ⟨d+m,mul_degree hm hd⟩

private def term (L : Dual ℝ V) (s : Finset G) (x : V) :=
  (-1:ℝ)^s.card * ∏ g ∈ s, L (ρ g x)

private theorem term_degree (L : Dual ℝ V) (s : Finset G) :
    Grid.Degree (Fintype.card G) (term ρ L s) := by
  classical
  apply increase (card_le_univ s)
  apply Grid.Degree.scale
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty];exact .const _ _
  | @insert g s hg ih =>
    simp only [card_insert_of_notMem hg,prod_insert hg]
    exact .mul (L.comp (ρ g)) ih

private theorem roots (L : Dual ℝ V) {d : ℕ} (hd : Fintype.card G ≤ d)
    (x : V) (a : G) :
    ∑ s ∈ univ.powerset, (L (ρ a x))^(d-s.card) * term ρ L s x = 0 := by
  classical
  let v := L (ρ a x)
  have hz : ∏ g : G, (v-L (ρ g x)) = 0 :=
    prod_eq_zero (mem_univ a) (sub_self v)
  rw [prod_sub (fun _ => v) (fun g => L (ρ g x))] at hz
  rw [← mul_zero (v^(d-Fintype.card G)),← hz,mul_sum]
  refine sum_congr rfl (fun s _ => ?_)
  rw [prod_const,card_sdiff_of_subset (subset_univ s),card_univ]
  have hs := card_le_univ s
  rw [show d-s.card = d-Fintype.card G + (Fintype.card G-s.card) by omega,pow_add]
  unfold term v
  ring

private theorem recurrence (L : Dual ℝ V) {d : ℕ} (hd : Fintype.card G ≤ d) :
    ∑ s ∈ univ.powerset, packet ρ (d-s.card) L * term ρ L s = 0 := by
  funext x
  simp only [Finset.sum_apply,Pi.mul_apply,packet_apply,sum_mul,Pi.zero_apply]
  rw [sum_comm]
  exact sum_eq_zero fun a _ => roots ρ L hd x a

private theorem transfer_cancel {f : V → ℝ} (hi : ∀ g x, f (ρ g x) = f x)
    (h : transfer ρ f ∈ S) : f ∈ S := by
  have hc : (Fintype.card G:ℝ) ≠ 0 := by positivity
  rw [transfer_const ρ hi] at h
  simpa only [inv_smul_smul₀ hc] using S.smul_mem h ((Fintype.card G:ℝ)⁻¹)

theorem all_packets (h : ∀ k ≤ Fintype.card G, ∀ L, packet ρ k L ∈ S)
    (d : ℕ) (L : Dual ℝ V) : packet ρ d L ∈ S := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases le_or_gt d (Fintype.card G) with hd|hd
    · exact h _ hd _
    have he := recurrence ρ L hd.le
    let t := (univ : Finset G).powerset.erase ∅
    have ha : packet ρ d L = - ∑ s ∈ t, packet ρ (d-s.card) L * term ρ L s := by
      rw [← add_sum_erase _ _ (show (∅ : Finset G) ∈ univ.powerset by simp)] at he
      have h₀ : term ρ L ∅ = 1 := by ext; simp [term]
      rw [card_empty,Nat.sub_zero,h₀,mul_one] at he
      exact eq_neg_of_add_eq_zero_left he
    apply transfer_cancel ρ S (packet_inv ρ _ _)
    rw [ha,map_neg,map_sum]
    apply S.neg_mem
    refine S.sum_mem (fun s hs => ?_)
    have hs' : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
    rw [transfer_factor ρ (packet_inv ρ _ _)]
    exact S.mul_mem (ih _ (by omega)) (packet_controls ρ S h (term_degree ρ L s))

theorem invariant_generated (h : ∀ k ≤ Fintype.card G, ∀ L, packet ρ k L ∈ S)
    {f : V → ℝ} (hf : f ∈ polys V) (hi : ∀ g x, f (ρ g x) = f x) : f ∈ S := by
  obtain ⟨d,hd⟩ := polynomial_degree hf
  exact transfer_cancel ρ S hi (packet_controls ρ S (fun k _ => all_packets ρ S h k) hd)

/-- A finite test on any dual basis. For each k up to the group order
it suffices to check sums of at most k basis vectors, with repetition. -/
theorem test_basis [FiniteDimensional ℝ V] {I : Type} [Fintype I]
    (b : Basis I ℝ (Dual ℝ V))
    (h : ∀ k ≤ Fintype.card G, ∀ l : List (Dual ℝ V), l.length ≤ k →
      (∀ w ∈ l, w ∈ Set.range b) → packet ρ k l.sum ∈ S) :
    ∀ k ≤ Fintype.card G, ∀ L, packet ρ k L ∈ S := by
  intro k hk L
  by_contra hn
  obtain ⟨Λ,hΛ,hker⟩ := Submodule.exists_le_ker_of_notMem
    (show packet ρ k L ∉ S.toSubmodule from hn)
  let Ξ := Λ.comp (transfer ρ)
  have hz (l : List (Dual ℝ V)) (hl : l.length ≤ k) (hb : ∀ w ∈ l, w ∈ Set.range b) :
      Wave.symbol Ξ k (0+l.sum) = 0 := by
    rw [zero_add]
    exact hker (show packet ρ k l.sum ∈ S.toSubmodule from h k hk l hl hb)
  have hm : L ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq];exact Submodule.mem_top
  have ht := Grid.simplex (Wave.symbol_degree Ξ k) hz L hm
  rw [zero_add] at ht
  exact hΛ ht

end OrbitMetric

namespace OrbitMetric
open Module

variable {G V ι : Type} [Group G] [Fintype G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : G →* (V →ₗ[ℝ] V)} {p : ι → V → ℝ}

/-- Finite certificate for the polynomial hypothesis in generator
stability. For a dihedral group the cutoff is 2n, independently of the
degree bound n imposed on the proposed generator list. -/
theorem generates_of_basis {I : Type} [Fintype I]
    (b : Basis I ℝ (Dual ℝ V)) (hp : ∀ i, p i ∈ polys V)
    (h : ∀ k ≤ Fintype.card G, ∀ l : List (Dual ℝ V), l.length ≤ k →
      (∀ w ∈ l, w ∈ Set.range b) →
        packet ρ k l.sum ∈ Algebra.adjoin ℝ (Set.range p)) : Generates ρ p :=
  ⟨hp,fun _ hf hi => invariant_generated ρ _ (test_basis ρ _ b h) hf hi⟩

end OrbitMetric
end Polygon
