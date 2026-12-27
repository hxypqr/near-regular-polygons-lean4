import Polygon.MirrorTangent

/-! The algebraic mirror span lemma, including the exceptional order eight.
The slice is encoded by linear edge variations. For even order its alternating
angular vector is specified by its edge coordinates. -/
noncomputable section
namespace Polygon.Mirror.Edges
open Real Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} [NeZero n]
    (D : Edges n E) {u : ℝ}

/-- The infinitesimal alternating angular deformation on the slice. -/
def IsAlternatingVector (e : E) : Prop :=
  (∀ j, D.length j e = 0) ∧ ∀ j : ℕ, D.direction j e = (-1)^j

lemma alternating_vector {e : E} (he : D.IsAlternatingVector e) :
    Alternating (fun j => D.direction j e) := by
  intro j
  have h := he.2 (j.val+1)
  rw [Nat.cast_succ, ZMod.natCast_zmod_val, pow_succ] at h
  have h' := he.2 j.val
  rw [ZMod.natCast_zmod_val] at h'
  change D.direction (j+1) e = -D.direction j e
  rw [h, h']
  ring

lemma even_kernel (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    {e : E} (he : D.IsAlternatingVector e) :
    (D.span u).dualCoannihilator = ℝ ∙ e := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hl,hη⟩ := (D.mem_annihilator hn h₆ hu x).mp hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨D.direction 0 x, sub_eq_zero.mp (D.separate _ ?_ ?_)⟩
    · intro j
      simp [he.1, hl]
    · intro j
      have ht := hη.power j.val
      have ht' := he.2 j.val
      simp only [ZMod.natCast_zmod_val] at ht ht'
      rw [map_sub, map_smul, smul_eq_mul, ht, ht']
      ring
  · rw [Submodule.span_le]
    apply Set.singleton_subset_iff.mpr
    exact (D.mem_annihilator hn h₆ hu e).mpr ⟨he.1, D.alternating_vector he⟩

lemma odd_kernel (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u) (ho : Odd n) :
    (D.span u).dualCoannihilator = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨hl,hη⟩ := (D.mem_annihilator hn h₆ hu x).mp hx
  exact D.separate x hl (hη.odd_zero ho)

/-- Relative first variation of the span-two chord at the regular polygon. -/
def chord : Dual ℝ E :=
  ((1:ℝ)/2) • (D.length 0 + D.length 1) +
    (tan (π/n)/2) • (D.direction 0 - D.direction 1)

theorem chord_apply {e : E} (he : D.IsAlternatingVector e) :
    D.chord e = tan (π/n) := by
  have h₀ : D.direction 0 e = 1 := by simpa using he.2 0
  have h₁ : D.direction 1 e = -1 := by simpa using he.2 1
  simp [chord, he.1, h₀, h₁]
  ring

lemma chord_ne_zero (hn : 5 ≤ n) {e : E} (he : D.IsAlternatingVector e) :
    D.chord e ≠ 0 := by
  rw [D.chord_apply he, tan_eq_sin_div_cos]
  have hp : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hc : 0 < cos (π/n) := cos_pos_of_mem_Ioo
    ⟨lt_trans (by linarith [pi_pos] : -(π/2) < 0) (by positivity),
      div_lt_div_of_pos_left pi_pos (by norm_num) hp⟩
  exact div_ne_zero (sine_ne_zero hn) hc.ne'

variable [FiniteDimensional ℝ E]

/-- For odd order the mirror differences span the full dual. -/
theorem odd_span (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u) (ho : Odd n) :
    D.span u = ⊤ := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D.span u),
    D.odd_kernel hn h₆ hu ho, Submodule.dualAnnihilator_bot]

/-- For even order the mirror differences span exactly the hyperplane
of covectors vanishing on the alternating deformation. -/
theorem even_span (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    {e : E} (he : D.IsAlternatingVector e) :
    D.span u = (ℝ ∙ e).dualAnnihilator := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D.span u),
    D.even_kernel hn h₆ hu he]

theorem extra_span (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    {e : E} (he : D.IsAlternatingVector e) {w : Dual ℝ E} (hw : w e ≠ 0) :
    D.span u ⊔ (ℝ ∙ w) = ⊤ := by
  have hz : (D.span u ⊔ (ℝ ∙ w)).dualCoannihilator = ⊥ := by
    rw [Submodule.dualCoannihilator_sup_eq, D.even_kernel hn h₆ hu he]
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := Submodule.mem_inf.mp hx
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    have hr := (Submodule.mem_dualCoannihilator _).mp hx₂ w (Submodule.mem_span_singleton_self w)
    rw [map_smul, smul_eq_mul] at hr
    rw [(mul_eq_zero.mp hr).resolve_right hw, zero_smul]
    exact Submodule.zero_mem _
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D.span u ⊔ (ℝ ∙ w)),
    hz, Submodule.dualAnnihilator_bot]

/-- Adding the span-two chord restores the full dual at even order. -/
theorem chord_span (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    {e : E} (he : D.IsAlternatingVector e) : D.span u ⊔ (ℝ ∙ D.chord) = ⊤ :=
  D.extra_span hn h₆ hu he (D.chord_ne_zero hn he)

end Polygon.Mirror.Edges

namespace Polygon.Mirror.Tangent
variable {n : ℕ} [NeZero n] {u : ℝ}

theorem alternating_is_vector (hn : 5 ≤ n) (he : Even n) :
    (data n).IsAlternatingVector (alternatingVector hn he) :=
  ⟨fun _ => rfl, signs_cast he⟩

/-- The mirror span for the full regular-polygon edge slice in odd order. -/
theorem odd_span (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u) (ho : Odd n) :
    (data n).span u = ⊤ := (data n).odd_span hn h₆ hu ho

/-- The mirror span for the full regular-polygon edge slice in even order. -/
theorem even_span (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u) (he : Even n) :
    (data n).span u = (ℝ ∙ alternatingVector hn he).dualAnnihilator :=
  (data n).even_span hn h₆ hu (alternating_is_vector hn he)

theorem chord_span (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u) (he : Even n) :
    (data n).span u ⊔ (ℝ ∙ (data n).chord) = ⊤ :=
  (data n).chord_span hn h₆ hu (alternating_is_vector hn he)

end Polygon.Mirror.Tangent

