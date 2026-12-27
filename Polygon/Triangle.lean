import Polygon.TriangleCalculus

/-!
# The triangle heat jets

The calculation takes place in the vector space of invariant germs
modulo constants and decomposable terms. The three generators are the
perimeter variation and the two power sums of the angle variations.
-/

noncomputable section
namespace Polygon.Triangle
open Real Set

variable {Q : Type*} [AddCommGroup Q] [Module ℝ Q]

/-- Class of a sum of three angle functions, with the linear term
annihilated by the angle-sum relation. -/
def angleClass (u : ℝ → ℝ) (p₂ p₃ : Q) : Q :=
  quadratic u • p₂ + cubic u • p₃

theorem recover_powers {S : Submodule ℝ Q} {p₂ p₃ : Q}
    (hf : angleClass f p₂ p₃ ∈ S) (hg : angleClass g p₂ p₃ ∈ S) :
    p₂ ∈ S ∧ p₃ ∈ S := by
  have h₂ : determinant • p₂ =
      cubic g • angleClass f p₂ p₃ - cubic f • angleClass g p₂ p₃ := by
    unfold determinant angleClass
    module
  have h₃ : determinant • p₃ =
      quadratic f • angleClass g p₂ p₃ - quadratic g • angleClass f p₂ p₃ := by
    unfold determinant angleClass
    module
  rw [← S.smul_mem_iff determinant_neg.ne, ← S.smul_mem_iff (x:=p₃) determinant_neg.ne,
    h₂,h₃]
  exact ⟨S.sub_mem (S.smul_mem _ hf) (S.smul_mem _ hg),
    S.sub_mem (S.smul_mem _ hg) (S.smul_mem _ hf)⟩

/-- Class of the corner sum. The three angles add up to π. -/
def cornerClass (p₂ p₃ : Q) := (π / 24) • angleClass f p₂ p₃

/-- The differential of L²/(4A) in the indecomposable quotient. -/
def ratioClass (L₀ A₀ : ℝ) (l a : Q) :=
  (L₀/(2*A₀)) • l - (L₀^2/(4*A₀^2)) • a

theorem powers_of_heat {S : Submodule ℝ Q} {p₂ p₃ l a c : Q} {L₀ A₀ : ℝ}
    (hcorner : c = cornerClass p₂ p₃)
    (hincircle : ratioClass L₀ A₀ l a = angleClass g p₂ p₃)
    (hl : l ∈ S) (ha : a ∈ S) (hc : c ∈ S) :
    p₂ ∈ S ∧ p₃ ∈ S := by
  apply recover_powers
  · rw [hcorner] at hc
    exact (S.smul_mem_iff (by positivity : π/24 ≠ 0)).mp hc
  · rw [← hincircle]
    exact S.sub_mem (S.smul_mem _ hl) (S.smul_mem _ ha)

private lemma span3_le {u v w : Q} {S : Submodule ℝ Q} :
    Submodule.span ℝ ({u,v,w} : Set Q) ≤ S ↔ u ∈ S ∧ v ∈ S ∧ w ∈ S := by
  simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
    SetLike.mem_coe]

/-- The area, perimeter and corner classes span exactly the same
subspace as the three basic generators. -/
theorem span_eq {p₂ p₃ l a c : Q} {L₀ A₀ : ℝ}
    (hL : 0 < L₀) (hA : 0 < A₀)
    (hcorner : c = cornerClass p₂ p₃)
    (hincircle : ratioClass L₀ A₀ l a = angleClass g p₂ p₃) :
    Submodule.span ℝ ({l,a,c} : Set Q) = Submodule.span ℝ ({l,p₂,p₃} : Set Q) := by
  apply le_antisymm
  · let S := Submodule.span ℝ ({l,p₂,p₃} : Set Q)
    obtain ⟨hl,h₂,h₃⟩ := (span3_le (u:=l) (v:=p₂) (w:=p₃)).mp le_rfl
    have hu (u) : angleClass u p₂ p₃ ∈ S := S.add_mem (S.smul_mem _ h₂) (S.smul_mem _ h₃)
    apply span3_le.mpr
    refine ⟨hl,?_,?_⟩
    · apply (S.smul_mem_iff (by positivity : L₀^2/(4*A₀^2) ≠ 0)).mp
      have he : (L₀^2/(4*A₀^2)) • a =
          (L₀/(2*A₀)) • l - angleClass g p₂ p₃ := by
        rw [← hincircle,ratioClass, sub_sub_cancel]
      rw [he]
      exact S.sub_mem (S.smul_mem _ hl) (hu g)
    · rw [hcorner]
      exact S.smul_mem _ (hu f)
  · obtain ⟨hl,ha,hc⟩ := (span3_le (u:=l) (v:=a) (w:=c)).mp le_rfl
    exact span3_le.mpr ⟨hl,powers_of_heat hcorner hincircle hl ha hc⟩

/-- The heat span is the entire space as soon as the standard three
classes generate it. -/
theorem heat_span {S : Submodule ℝ Q} {p₂ p₃ l a c : Q} {L₀ A₀ : ℝ}
    (hcorner : c = cornerClass p₂ p₃)
    (hincircle : ratioClass L₀ A₀ l a = angleClass g p₂ p₃)
    (hl : l ∈ S) (ha : a ∈ S) (hc : c ∈ S)
    (hgen : Submodule.span ℝ ({l,p₂,p₃} : Set Q) = ⊤) : S = ⊤ := by
  apply top_unique
  rw [← hgen]
  exact span3_le.mpr ⟨hl,powers_of_heat hcorner hincircle hl ha hc⟩

section Quotient

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- A linear map to a vector space of indecomposables satisfies the
product rule at the evaluation map. -/
def AtPoint (ε : R →ₐ[ℝ] ℝ) (D : R →ₗ[ℝ] Q) : Prop :=
  ∀ u v, D (u*v) = ε u • D v + ε v • D u

variable {ε : R →ₐ[ℝ] ℝ} {D : R →ₗ[ℝ] Q}

lemma AtPoint.one (h : AtPoint ε D) : D 1 = 0 := by
  have he := h 1 1
  rw [one_mul,map_one ε,one_smul] at he
  exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← he,add_zero])

/-- Pass the corner identity to the indecomposable quotient. -/
lemma AtPoint.corner (h : AtPoint ε D) {C F : R}
    (hc : (24:ℝ) • C = π • F - 1) :
    D C = (π/24) • D F := by
  have he := congrArg D hc
  rw [map_smul,map_sub,map_smul,h.one,sub_zero] at he
  calc
    D C = (24:ℝ)⁻¹ • ((24:ℝ) • D C) := (inv_smul_smul₀ (by norm_num) _).symm
    _ = (π/24) • D F := by rw [he,smul_smul,inv_mul_eq_div]

/-- Differential of the incircle formula, proved from the product rule. -/
lemma AtPoint.incircle (h : AtPoint ε D) {L A U : R}
    (hA : 0 < ε A) (hu : L^2 = (4:ℝ) • (A*U)) :
    ratioClass (ε L) (ε A) (D L) (D A) = D U := by
  have he := congrArg D hu
  rw [pow_two,h,map_smul,h] at he
  have hval := congrArg ε hu
  rw [map_pow,map_smul,map_mul,smul_eq_mul] at hval
  have ha : (4*ε A)*(ε L/(2*ε A)) = 2*ε L := by field_simp; ring
  have hb : (4*ε A)*((ε L)^2/(4*(ε A)^2)) = 4*ε U := by
    rw [hval]
    field_simp
  have he' : (4*ε A) • ratioClass (ε L) (ε A) (D L) (D A) = (4*ε A) • D U := by
    rw [ratioClass,smul_sub,smul_smul,smul_smul,ha,hb]
    have hl : (2*ε L) • D L = ε L • D L + ε L • D L := by module
    rw [hl,he]
    module
  have hinv := congrArg (fun v : Q => (4*ε A)⁻¹ • v) he'
  simpa only [inv_smul_smul₀ (by positivity : 4*ε A ≠ 0)] using hinv

/-- Generation in a quotient, starting with the two exact identities
in the algebra of invariant germs. -/
theorem span_of_identities (h : AtPoint ε D) {L A C F U : R}
    (hL : 0 < ε L) (hA : 0 < ε A)
    (hc : (24:ℝ) • C = π • F - 1)
    (hu : L^2 = (4:ℝ) • (A*U))
    {p₂ p₃ : Q} (hf : D F = angleClass f p₂ p₃) (hg : D U = angleClass g p₂ p₃) :
    Submodule.span ℝ ({D L,D A,D C} : Set Q) =
    Submodule.span ℝ ({D L,p₂,p₃} : Set Q) := by
  apply span_eq hL hA
  · rw [h.corner hc,hf]
    rfl
  exact (h.incircle hA hu).trans hg

end Quotient

section Coordinates

abbrev Jet := Fin 3 → ℝ

def perimeter : Jet := ![1,0,0]
def power₂ : Jet := ![0,1,0]
def power₃ : Jet := ![0,0,1]
def area (L₀ A₀ : ℝ) : Jet :=
  (2*A₀/L₀) • perimeter - (4*A₀^2/L₀^2) • angleClass g power₂ power₃
def corner : Jet := cornerClass power₂ power₃

lemma ratio_area {L₀ A₀ : ℝ} (hL : 0 < L₀) (hA : 0 < A₀) :
    ratioClass L₀ A₀ perimeter (area L₀ A₀) = angleClass g power₂ power₃ := by
  have h₁ : L₀^2/(4*A₀^2)*(2*A₀/L₀) = L₀/(2*A₀) := by field_simp; norm_num
  have h₂ : L₀^2/(4*A₀^2)*(4*A₀^2/L₀^2) = 1 := by field_simp
  rw [ratioClass,area,smul_sub,smul_smul,smul_smul,h₁,h₂,one_smul,sub_sub_cancel]

lemma coordinate_span :
    Submodule.span ℝ ({perimeter,power₂,power₃} : Set Jet) = ⊤ := by
  let S := Submodule.span ℝ ({perimeter,power₂,power₃} : Set Jet)
  obtain ⟨hl,h₂,h₃⟩ := (span3_le (u:=perimeter) (v:=power₂) (w:=power₃)).mp le_rfl
  apply top_unique
  intro v _
  have he : v = v 0 • perimeter + v 1 • power₂ + v 2 • power₃ := by
    ext i
    fin_cases i <;> simp [perimeter,power₂,power₃]
  rw [he]
  exact S.add_mem (S.add_mem (S.smul_mem _ hl) (S.smul_mem _ h₂)) (S.smul_mem _ h₃)

/-- Unconditional spanning result in the power-sum coordinates, for
arbitrary positive reference perimeter and area. -/
theorem triangle_jet_span {L₀ A₀ : ℝ} (hL : 0 < L₀) (hA : 0 < A₀) :
    Submodule.span ℝ ({perimeter, area L₀ A₀, corner} : Set Jet) = ⊤ :=
  (span_eq hL hA rfl (ratio_area hL hA)).trans coordinate_span

end Coordinates

end Polygon.Triangle
