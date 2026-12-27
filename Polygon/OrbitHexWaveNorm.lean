import Polygon.OrbitHexWaveIsolation

/-! Orthogonal equivalence of Eisenstein displacements of a fixed
selected norm. Multiplication by a conjugate avoids an appeal to
unique factorisation in a new ring. -/
namespace Polygon.Hexagon.Packet

def Q (a b : ℤ) : ℤ := a^2+a*b+b^2

def Selected (n : ℤ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ (n = p ∨ n = 3*p)

variable {n x y a b : ℤ}

lemma Selected.pos (h : Selected n) : 0 < n := by
  obtain ⟨p,_,_,hp⟩ := h
  omega

lemma Selected.squarefree (h : Selected n) : Squarefree n := by
  obtain ⟨p,hp,hp3,rfl|rfl⟩ := h
  · exact (Nat.prime_iff_prime_int.mp hp).squarefree
  · rw [show (3:ℤ)*p = ↑(3*p) by push_cast;rfl, Int.squarefree_natCast]
    exact (Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_three hp).mpr hp3.ne)).mpr
      ⟨Nat.prime_three.prime.squarefree,hp.prime.squarefree⟩

theorem primitive (h : Selected (Q x y)) {d : ℤ} (hx : d ∣ x) (hy : d ∣ y) : IsUnit d := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact h.squarefree d ⟨Q u v,by unfold Q; ring⟩

private lemma ramified (hx : (3:ℤ) ∣ Q x y) : (3:ℤ) ∣ x-y := by
  have h : Prime (3:ℤ) := by norm_num
  apply h.dvd_of_dvd_pow (n:=2)
  rw [show (x-y)^2 = Q x y - 3*(x*y) by unfold Q;ring]
  exact dvd_sub hx (dvd_mul_right _ _)

private lemma orientation (h : Selected n) (hz : Q x y = n) (hw : Q a b = n) :
    n ∣ y*a-x*b ∨ n ∣ x*b+y*a+y*b := by
  obtain ⟨p,hp,hp3,hn⟩ := h
  have hd : (p:ℤ) ∣ n := by
    rcases hn with rfl|rfl
    · exact dvd_refl _
    · exact dvd_mul_left _ _
  have hid : (y*a-x*b)*(x*b+y*a+y*b) = n*(y^2-b^2) := by
    linear_combination (norm:= (unfold Q;ring)) y^2*hw - b^2*hz
  have hf := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (hid.symm ▸
    (dvd_mul_of_dvd_left hd (y^2-b^2)))
  rcases hn with rfl|rfl
  · exact hf
  have h1 := ramified (hz.symm ▸ dvd_mul_right (3:ℤ) (p:ℤ))
  have h2 := ramified (hw.symm ▸ dvd_mul_right (3:ℤ) (p:ℤ))
  have hv : (3:ℤ) ∣ y*a-x*b := by
    rw [show y*a-x*b = y*(a-b)-(x-y)*b by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _)
  have hs : (3:ℤ) ∣ x*b+y*a+y*b := by
    rw [show x*b+y*a+y*b = y*(a-b)+(x-y)*b+3*(y*b) by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _)) (dvd_mul_right _ _)
  have hc : IsCoprime (3:ℤ) (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using (Nat.coprime_primes Nat.prime_three hp).mpr hp3.ne
  exact hf.imp (hc.mul_dvd hv) (hc.mul_dvd hs)

private lemma divide_pair (h : Selected n) (he : Q x y = n^2) (hd : n ∣ y) :
    ∃ u v : ℤ, Q u v = 1 ∧ x = n*u ∧ y = n*v := by
  have hx : n ∣ x := by
    apply (h.squarefree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    rw [show x^2 = Q x y - (x+y)*y by unfold Q; ring,he]
    exact dvd_sub (dvd_pow_self _ (by decide)) (dvd_mul_of_dvd_right hd _)
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hd
  refine ⟨u,v,?_,rfl,rfl⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 h.pos.ne')
  rw [mul_one]
  exact (show n^2 * Q u v = Q (n*u) (n*v) by unfold Q;ring).trans he

/-- D₆ acts by a unit followed, optionally, by conjugation. -/
def Orbit (a b x y : ℤ) : Prop :=
  ∃ u v : ℤ, Q u v = 1 ∧
    ((x = u*a-v*b ∧ y = v*a+u*b+v*b) ∨ (x = u*(a+b)+v*b ∧ y = v*a-u*b))

theorem associates (h : Selected n) (hz : Q x y = n) (hw : Q a b = n) : Orbit a b x y := by
  rcases orientation h hz hw with hv|hs
  · have hi : Q (x*(a+b)+y*b) (y*a-x*b) = n^2 := by
      rw [sq,← hz,show Q x y * Q x y = Q x y * Q a b by rw [hw,hz]]
      unfold Q; ring
    obtain ⟨u,v,hu,he,hf⟩ := divide_pair h hi hv
    refine ⟨u,v,hu,Or.inl ⟨?_,?_⟩⟩
    · apply mul_left_cancel₀ h.pos.ne'
      linear_combination (norm:= (unfold Q;ring)) a*he-b*hf-x*hw
    · apply mul_left_cancel₀ h.pos.ne'
      linear_combination (norm:= (unfold Q;ring)) b*he+(a+b)*hf-y*hw
  · have hi : Q (x*a-y*b) (x*b+y*a+y*b) = n^2 := by
      rw [sq,← hz,show Q x y * Q x y = Q x y * Q a b by rw [hw,hz]]
      unfold Q; ring
    obtain ⟨u,v,hu,he,hf⟩ := divide_pair h hi hs
    refine ⟨u,v,hu,Or.inr ⟨?_,?_⟩⟩
    · apply mul_left_cancel₀ h.pos.ne'
      linear_combination (norm:= (unfold Q;ring)) (a+b)*he+b*hf-x*hw
    · apply mul_left_cancel₀ h.pos.ne'
      linear_combination (norm:= (unfold Q;ring)) a*hf-b*he-y*hw

lemma unit_list (h : Q x y = 1) :
    (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = -1 ∧ y = 1) ∨
    (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 1 ∧ y = -1) := by
  unfold Q at h
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x+2*y)]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2*x+y)]
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at *

end Polygon.Hexagon.Packet
