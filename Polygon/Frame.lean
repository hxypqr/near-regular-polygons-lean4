import Polygon.Contact

/-! A finite certificate for an intersection of moving half-planes. Successive
vertices suffice to test every separating functional. -/
noncomputable section
namespace Polygon.Contact
open Set Metric Real
open scoped RealInnerProductSpace

def dot (w : Plane) : Plane →ₗ[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ Plane w).toLinearMap

@[simp] theorem dot_eval (w x : Plane) : dot w x = ⟪w,x⟫ := rfl

variable {n : ℕ} [NeZero n] {w v : Fin n → Plane} {b : Fin n → ℝ}

def region (w : Fin n → Plane) (b : Fin n → ℝ) : Set Plane :=
  {x | ∀ i, dot (w i) x ≤ b i}

structure Frame (w : Fin n → Plane) (b : Fin n → ℝ) (v : Fin n → Plane) : Prop where
  start : ∀ i, dot (w i) (v i) = b i
  finish : ∀ i, dot (w i) (v (i+1)) = b i
  strict : ∀ i j, j ≠ i → j ≠ i+1 → dot (w i) (v j) < b i
  joint : ∀ i x y, dot (w (i-1)) x = dot (w (i-1)) y → dot (w i) x = dot (w i) y → x = y

namespace Frame
variable (h : Frame w b v)
include h

lemma prev (i : Fin n) : dot (w (i-1)) (v i) = b (i-1) := by
  simpa only [sub_add_cancel] using h.finish (i-1)

lemma vertex_mem (j : Fin n) : v j ∈ region w b := by
  intro i
  by_cases h₁ : j = i
  · rw [h₁,h.start]
  by_cases h₂ : j = i+1
  · rw [h₂,h.finish]
  exact (h.strict i j h₁ h₂).le

lemma extreme (i : Fin n) : v i ∈ (region w b).extremePoints ℝ := by
  refine ⟨h.vertex_mem i, ?_⟩
  rintro x hx y hy ⟨a,c,ha,hc,hs,he⟩
  have eq (j : Fin n) (hj : dot (w j) (v i) = b j) : dot (w j) x = dot (w j) (v i) := by
    have hu := hy j
    have hz := hj
    rw [← he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
    rw [hj]
    exact le_antisymm (hx j) (by
      by_contra! ht
      nlinarith [mul_lt_mul_of_pos_left ht ha, mul_le_mul_of_nonneg_left hu hc.le,
        congrArg (fun z : ℝ => z*b j) hs])
  exact h.joint i _ _ (eq _ (h.prev i)) (eq _ (h.start i))

omit h in
lemma adjacent_ne (hn : 3 ≤ n) (i : Fin n) :
    i-1 ≠ i ∧ i+1 ≠ i ∧ i-1 ≠ i+1 := by
  have ho : (1:Fin n) ≠ 0 := by
    intro he
    have ht := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),Fin.val_zero] at ht
    omega
  have ht : (1:Fin n)+1 ≠ 0 := by
    intro he
    have hu := congrArg Fin.val he
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < n),Fin.val_zero] at hu
    omega
  refine ⟨fun he => ho (by simpa using (sub_eq_iff_eq_add.mp he).symm),
    fun he => ho (by simpa using he), fun he => ht ?_⟩
  have hh := (sub_eq_iff_eq_add.mp he).symm
  simpa only [add_assoc,add_eq_left] using hh

lemma injective (hn : 3 ≤ n) : Function.Injective v := by
  intro i j he
  by_contra hj
  by_cases ha : j = i+1
  · have hh := h.strict (i-1) j (by rw [ha]; exact (adjacent_ne hn i).2.2.symm)
      (by rw [sub_add_cancel]; exact Ne.symm hj)
    rw [← he,h.prev] at hh
    exact (lt_irrefl _ hh)
  exact (h.strict i j (Ne.symm hj) ha).ne (by rw [← he,h.start])

theorem hull (hn : 3 ≤ n) : region w b = convexHull ℝ (range v) := by
  refine Subset.antisymm ?_ (convexHull_min (by
    rintro _ ⟨i,rfl⟩
    exact h.vertex_mem i) ?_)
  · intro x hx
    by_contra hout
    have hc := (finite_range v).isCompact_convexHull ℝ
    obtain ⟨L,c,hL,hx'⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (range v)) hc.isClosed hout
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin n => L (v j)) Finset.univ_nonempty
    have hA := h.strict (i-1) (i+1) (adjacent_ne hn i).2.2.symm
      (by rw [sub_add_cancel]; exact (adjacent_ne hn i).2.1)
    have hB := h.strict i (i-1) (adjacent_ne hn i).1 (adjacent_ne hn i).2.2
    let s := (b (i-1) - dot (w (i-1)) x) / (b (i-1) - dot (w (i-1)) (v (i+1)))
    let t := (b i - dot (w i) x) / (b i - dot (w i) (v (i-1)))
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (hx _)) (sub_nonneg.mpr hA.le)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx _)) (sub_nonneg.mpr hB.le)
    have he : x = v i + s • (v (i+1) - v i) + t • (v (i-1) - v i) := by
      apply h.joint i
      · simp only [map_add,map_smul,map_sub,smul_eq_mul,h.prev,h.start,
          sub_self,mul_zero,add_zero]
        have e := div_mul_cancel₀ (b (i-1) - dot (w (i-1)) x) (sub_pos.mpr hA).ne'
        unfold s
        linarith
      · simp only [map_add,map_smul,map_sub,smul_eq_mul,h.start,h.finish,
          sub_self,mul_zero,add_zero]
        have e := div_mul_cancel₀ (b i - dot (w i) x) (sub_pos.mpr hB).ne'
        unfold t
        linarith
    have he' := hL _ (subset_convexHull ℝ (range v) (mem_range_self i))
    rw [he,map_add,map_add,map_smul,map_smul,map_sub,map_sub,smul_eq_mul,smul_eq_mul] at hx'
    linarith [mul_nonpos_of_nonneg_of_nonpos hs
      (sub_nonpos.mpr (hi (i+1) (Finset.mem_univ _))),
      mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (hi (i-1) (Finset.mem_univ _)))]
  · intro x hx y hy a c ha hc he i
    exact (convex_halfSpace_le (dot (w i)).isLinear (b i)) (hx i) (hy i) ha hc he

theorem polygon (hn : 3 ≤ n) {K : Body} (hk : K.pts ⊆ region w b) :
    ∃ Q : Body, Q.pts = region w b ∧ NGon n Q := by
  have he : (region w b).extremePoints ℝ = range v := by
    refine Subset.antisymm ?_ ?_
    · rw [h.hull hn]
      exact extremePoints_convexHull_subset
    · rintro _ ⟨i,rfl⟩
      exact h.extreme i
  have hc : IsCompact (region w b) := by
    rw [h.hull hn]
    exact (finite_range v).isCompact_convexHull ℝ
  have hv : Convex ℝ (region w b) := by rw [h.hull hn]; exact convex_convexHull ℝ _
  refine ⟨⟨region w b,hc,hv,K.inside.mono (interior_mono hk)⟩,rfl,?_⟩
  change ((region w b).extremePoints ℝ).Finite ∧ ((region w b).extremePoints ℝ).ncard = n
  rw [he,ncard_range_of_injective (h.injective hn)]
  exact ⟨finite_range _,by simp⟩
end Frame
end Polygon.Contact
