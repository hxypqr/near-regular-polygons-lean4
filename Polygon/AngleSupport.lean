import Polygon.Angles

/-!
# Equal gaps determine the normal support

Choose the origin of angular coordinates at a support direction and
cut the circle there. All complementary open arcs then lie in [0, 2π].
A family of n disjoint gaps of length 2π/n must tile this interval up
to its grid points.
-/

noncomputable section
namespace Polygon.Angles
open MeasureTheory Real Set Filter

variable {ι : Type*} {n : ℕ}

private lemma separated {a b h : ℝ} (hab : a ≤ b)
    (hd : Disjoint (Ioo a (a+h)) (Ioo b (b+h))) : a+h ≤ b := by
  rw [Ioo_disjoint_Ioo, min_eq_left (add_le_add_left hab h), max_eq_right hab] at hd
  exact hd

private lemma sorted_range {a : ι → ℝ} {h : ℝ}
    (hn : 0 < n) (hf : Finite ι) (hc : Nat.card ι = n)
    (hh : 0 < h) (hl : ∀ i, 0 ≤ a i) (hu : ∀ i, a i + h ≤ n*h)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (a i + h)) (Ioo (a j) (a j + h))) :
    range a = range (fun k : Fin n => (k.val:ℝ)*h) := by
  classical
  letI := Fintype.ofFinite ι
  have hinj : Function.Injective a := by
    intro i j he
    by_contra hne
    have hsep := separated he.le (hd i j hne)
    linarith
  let s := Finset.univ.image a
  have hcard : s.card = n := by
    rw [Nat.card_eq_fintype_card] at hc
    simpa [s, Finset.card_image_of_injective _ hinj] using hc
  have hs : (s : Set ℝ) = range a := by simp [s]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let e := s.orderEmbOfFin hcard
  have he (i) : ∃ j, a j = e i := by
    rw [← mem_range,← hs]
    exact s.orderEmbOfFin_mem hcard i
  let f := fun i : Fin (k+1) => e i - (i.val:ℝ)*h
  have hmono : Monotone f := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    obtain ⟨j,hj⟩ := he i.castSucc
    obtain ⟨l,hl⟩ := he i.succ
    have hlt : a j < a l := by rw [hj,hl]; exact e.strictMono Fin.castSucc_lt_succ
    have hsep := separated hlt.le (hd j l (fun heq => hlt.ne (by rw [heq])))
    simp only [f, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, ← hj, ← hl]
    linarith
  have hf₁ : 0 ≤ f 0 := by
    obtain ⟨j,hj⟩ := he 0
    simpa [f, ← hj] using hl j
  have hf₂ : f (Fin.last k) ≤ 0 := by
    obtain ⟨j,hj⟩ := he (Fin.last k)
    have h := hu j
    rw [hj,Nat.cast_succ] at h
    simp only [f, Fin.val_last]
    linarith
  have heq : (e : Fin (k+1) → ℝ) = fun i => (i.val:ℝ)*h := by
    funext i
    exact sub_eq_zero.mp (le_antisymm ((hmono (Fin.le_last i)).trans hf₂)
      (hf₁.trans (hmono (Fin.zero_le i))))
  rw [← hs,← s.range_orderEmbOfFin hcard]
  exact congrArg range heq

private lemma complement_grid {h : ℝ} (hh : 0 < h) :
    Ico 0 ((n:ℝ)*h) \ (⋃ i : Fin n, Ioo ((i.val:ℝ)*h) ((i.val:ℝ)*h+h)) =
    range (fun i : Fin n => (i.val:ℝ)*h) := by
  ext x
  constructor
  · rintro ⟨⟨hx,hu⟩,hgap⟩
    have hp := div_nonneg hx hh.le
    let i : Fin n := ⟨⌊x/h⌋₊, (Nat.floor_lt hp).mpr ((div_lt_iff₀ hh).mpr hu)⟩
    have hl : (i.val:ℝ)*h ≤ x := (le_div_iff₀ hh).mp (Nat.floor_le hp)
    refine ⟨i, hl.eq_or_lt.resolve_right ?_⟩
    intro hlt
    apply hgap
    apply mem_iUnion.mpr
    refine ⟨i,hlt,?_⟩
    rw [← add_one_mul]
    exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x/h))
  · rintro ⟨i,rfl⟩
    refine ⟨⟨by positivity, mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt) hh⟩,?_⟩
    intro he
    obtain ⟨j,hj₁,hj₂⟩ := mem_iUnion.mp he
    have hj : j.val < i.val := by exact_mod_cast (mul_lt_mul_iff_left₀ hh).mp hj₁
    have hj' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast hj
    exact (not_lt.mpr (by simpa [add_mul] using mul_le_mul_of_nonneg_right hj' hh.le)) hj₂

/-- In angular coordinates starting at a support point, n complementary
gaps of length 2π/n imply the support is the regular grid. -/
theorem support_of_equal_gaps {a δ : ι → ℝ} {S : Set ℝ}
    (hn : 0 < n) (hf : Finite ι) (hc : Nat.card ι = n)
    (hlen : ∀ i, δ i = 2*π/n)
    (hl : ∀ i, 0 ≤ a i) (hu : ∀ i, a i + δ i ≤ 2*π)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (a i + δ i)) (Ioo (a j) (a j + δ j)))
    (hs : S = Ico 0 (2*π) \ (⋃ i, Ioo (a i) (a i + δ i))) :
    S = range (fun i : Fin n => (i.val:ℝ)*(2*π/n)) := by
  let h := 2*π/n
  have hh : 0 < h := by unfold h; positivity
  have nh : n*h = 2*π := by unfold h; field_simp
  have hu' : ∀ i, a i + h ≤ n*h := by
    intro i
    rw [nh, show h = δ i from (hlen i).symm]
    exact hu i
  have hd' : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (a i + h)) (Ioo (a j) (a j + h)) := by
    simpa only [hlen] using hd
  have heq := sorted_range hn hf hc hh hl hu' hd'
  let arc := fun x => Ioo x (x+h)
  have harc : (⋃ i, arc (a i)) = ⋃ j : Fin n, arc ((j.val:ℝ)*h) := by
    rw [← biUnion_range (g:=arc) (f:=a), heq, biUnion_range]
  simp only [hlen] at hs
  change S = Ico 0 (2*π) \ (⋃ i, arc (a i)) at hs
  rw [hs, harc]
  nth_rw 1 [← nh]
  exact complement_grid (n:=n) hh

end Polygon.Angles
