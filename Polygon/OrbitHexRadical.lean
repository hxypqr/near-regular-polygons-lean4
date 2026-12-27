import Polygon.Radicals

/-! # The radical basis of a multiquadratic order

Squarefree products of distinct primes are separated by the
characters of the algebraic closure used for the arm lengths. -/
noncomputable section
namespace Polygon
namespace Hexagon.Radical
open Real Finset
variable {ι : Type} [DecidableEq ι] (p : ι → ℕ)

def delta (s t : Finset ι) := (s \ t) ∪ (t \ s)

theorem delta_nonempty {s t : Finset ι} (h : s ≠ t) : (delta s t).Nonempty := by
  by_contra he
  apply h
  ext i
  have hi : i ∉ delta s t := fun ha => he ⟨_,ha⟩
  simp only [delta,mem_union,mem_sdiff] at hi
  tauto

theorem multiply {A : Type} [CommRing A] (r : ι → A) (hr : ∀ i, r i ^ 2 = p i)
    (s t : Finset ι) :
    (∏ i ∈ s, r i) * (∏ i ∈ t, r i) =
      (↑(∏ i ∈ s ∩ t, p i) : A) * ∏ i ∈ delta s t, r i := by
  have hd : Disjoint (s \ t) (t \ s) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have hx : (↑(∏ i ∈ s ∩ t, p i) : A) = (∏ i ∈ s ∩ t, r i)^2 := by
    rw [Nat.cast_prod,← prod_pow]
    exact prod_congr rfl fun i _ => (hr i).symm
  rw [delta,prod_union hd,hx,← prod_inter_mul_prod_sdiff s t r,
    ← prod_inter_mul_prod_sdiff t s r,inter_comm t s]
  ring

omit [DecidableEq ι] in
theorem nonsquare (hp : ∀ i, Nat.Prime (p i)) (hi : Function.Injective p)
    {s : Finset ι} (hs : s.Nonempty) : ¬IsSquare (∏ i ∈ s, p i) := by
  classical
  obtain ⟨i,his⟩ := hs
  rintro ⟨a,ha⟩
  have hd : p i ∣ a*a := ha ▸ dvd_prod_of_mem p his
  have hd' : p i ∣ a := or_self_iff.mp ((hp i).dvd_mul.mp hd)
  obtain ⟨b,rfl⟩ := hd'
  rw [← mul_prod_erase s p his,mul_assoc] at ha
  have hb := Nat.eq_of_mul_eq_mul_left (hp i).pos ha
  have hu : p i ∣ ∏ j ∈ s.erase i, p j := by
    rw [hb]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨j,hj,hj'⟩ := ((hp i).prime.dvd_finsetProd_iff p).mp hu
  exact (mem_erase.mp hj).1 (hi ((hp j).dvd_iff_eq (hp i).ne_one |>.mp hj'))

def base : Subfield ℝ := (Rat.castHom ℝ).fieldRange

lemma nat_base (n : ℕ) : (n:ℝ) ∈ base := by
  refine ⟨(n:ℚ),?_⟩
  exact Rat.cast_natCast n

def word (s : Finset ι) := ∏ i ∈ s, √(p i)

omit [DecidableEq ι] in
lemma word_sq (s : Finset ι) : word p s ^ 2 = ↑(∏ i ∈ s, p i) := by
  rw [word,← prod_pow,Nat.cast_prod]
  exact prod_congr rfl fun _ _ => sq_sqrt (by positivity)

omit [DecidableEq ι] in
def root (hp : ∀ i, Nat.Prime (p i)) (s : Finset ι) : Radicals.Root base :=
  ⟨word p s,prod_pos fun i _ => Real.sqrt_pos.mpr (by exact_mod_cast (hp i).pos),
    by rw [word_sq]; exact nat_base _⟩

theorem independent [Fintype ι] (hp : ∀ i, Nat.Prime (p i)) (hi : Function.Injective p) :
    LinearIndependent base (word p) := by
  apply Radicals.independent (a:=root p hp)
  intro s t hst h
  have h₁ : word p s * word p t ∈ base := by
    have h₂ : word p s / word p t ∈ base := h
    have hv := base.mul_mem h₂ (show word p t ^ 2 ∈ base from (root p hp t).property.2)
    have hn : word p t ≠ 0 := (root p hp t).property.1.ne'
    convert hv using 1
    field_simp
  have hm : word p s * word p t = (↑(∏ i ∈ s ∩ t, p i) : ℝ) * word p (delta s t) :=
    multiply p (fun i => √(p i)) (fun _ => sq_sqrt (by positivity)) s t
  rw [hm] at h₁
  have hne : (↑(∏ i ∈ s ∩ t, p i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => (hp i).ne_zero)
  have hu := base.div_mem h₁ (nat_base (∏ i ∈ s ∩ t, p i))
  rw [mul_div_cancel_left₀ _ hne] at hu
  have he : word p (delta s t) = √((∏ i ∈ delta s t, p i : ℕ) : ℝ) := by
    rw [← word_sq]
    exact (Real.sqrt_sq (root p hp (delta s t)).property.1.le).symm
  rw [he] at hu
  exact irrational_sqrt_natCast_iff.mpr (nonsquare p hp hi (delta_nonempty hst)) hu

end Hexagon.Radical
end Polygon
