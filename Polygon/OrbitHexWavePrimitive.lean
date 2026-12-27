import Polygon.OrbitHexWaveDirections

/-! Primitivity excludes all intermediate lattice points, regardless of
which side pattern was used in developing the arm. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Physical Transfer OrbitMark

lemma primitive_ray {x y : ℤ} (h : Selected (Q x y)) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ¬ Lattice (t • lat x y) := by
  rintro ⟨u,v,he⟩
  rw [lat_smul] at he
  obtain ⟨hu,hv⟩ := lat_injective he
  have hg := Int.isUnit_iff.mp (primitive h (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y))
  have hm : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr (by omega)
  obtain ⟨a,b,hab⟩ := hm
  have hr : (a:ℝ)*x+b*y = 1 := by exact_mod_cast hab
  have hi : t = ↑(a*u+b*v) := by
    push_cast
    rw [← hu,← hv]
    linear_combination -t*hr
  rw [hi] at ht
  have h1 : 0 < a*u+b*v := by exact_mod_cast ht.1
  have h2 : a*u+b*v < 1 := by exact_mod_cast ht.2
  omega

lemma selected_norm {p : Leg 6} {x y : ℤ} (j : Fin 12) (i : Fin 3)
    (h : p.length 0 = segment j i) (hc : outgoing p = lat x y) : Selected (Q x y) := by
  have he := norm_integer hc
  rw [h] at he
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
  · change √(radicand 17)^2 = _ at he
    rw [sq_sqrt (by positivity)] at he
    exact ⟨radicand 17,prime_samples 0,large_samples 0,Or.inl (by exact_mod_cast he.symm)⟩
  · change √(radicand 24)^2 = _ at he
    rw [sq_sqrt (by positivity)] at he
    exact ⟨radicand 24,prime_samples 1,large_samples 1,Or.inl (by exact_mod_cast he.symm)⟩
  · change (√3*√(radicand (trials j)))^2 = _ at he
    rw [mul_pow,sq_sqrt (by norm_num),sq_sqrt (by positivity)] at he
    have hp := prime_samples (Concrete.index j)
    have hg := large_samples (Concrete.index j)
    rw [Concrete.index,trial_parameters] at hp hg
    exact ⟨_,hp,hg,Or.inr (by exact_mod_cast he.symm)⟩

theorem no_intermediate {p : Leg 6} (j : Fin 12) (i : Fin 3) (h : p.length 0 = segment j i)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ¬ Lattice (vertex 6 p.start + t • outgoing p) := by
  intro hh
  have hv := hh.sub (vertex_mem p.start)
  rw [add_sub_cancel_left] at hv
  obtain ⟨x,y,hxy⟩ := outgoing_mem p
  rw [hxy] at hv
  exact primitive_ray (selected_norm j i h hxy) ht hv

end Polygon.Hexagon.Packet
