import Polygon.Capacity

/-! The limiting eigenbasis of the outer domains can depend on the cut
sequence. An orthogonal change of basis preserves each cluster response. -/
noncomputable section
namespace Polygon.Capacity
open Clusters MeasureTheory Filter Finset
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {z : ℕ → ℝ} {g g' : ℕ → Y → ℝ}

def vector (I : Finset ℕ) (g : ℕ → Y → ℝ) (x : Y) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun j : I => g j.val x)

omit [MeasurableSpace Y] in
lemma vector_norm (I : Finset ℕ) (g : ℕ → Y → ℝ) (x : Y) :
    ‖vector I g x‖^2 = ∑ j ∈ I, (g j x)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact I.sum_attach (fun j => (g j x)^2)

/-- Equality up to an orthogonal change of coordinates on each eigenspace. -/
def Rotates (z : ℕ → ℝ) (g g' : ℕ → Y → ℝ) : Prop :=
  (∀ j, Measurable (g' j)) ∧ ∀ (Λ : Set.range z) (I : Finset ℕ),
    (∀ j, j ∈ I ↔ z j = Λ.val) →
      ∃ U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I,
        ∀ x, vector I g' x = U (vector I g x)

theorem Rotates.eq (h : Rotates z g g') (Λ : Set.range z) (I : Finset ℕ)
    (hI : ∀ j, j ∈ I ↔ z j = Λ.val) (x : Y) :
    (∑ j ∈ I, (g' j x)^2) = ∑ j ∈ I, (g j x)^2 := by
  obtain ⟨U,hU⟩ := h.2 Λ I hI
  rw [← vector_norm,← vector_norm,hU,U.norm_map]

theorem Rotates.integrable (h : Rotates z g g') (hg : Growth z g)
    {μ : Measure Y} [IsProbabilityMeasure μ] (Λ : Set.range z) (I : Finset ℕ)
    (hI : ∀ j, j ∈ I ↔ z j = Λ.val) (j : ℕ) (hj : j ∈ I) :
    Integrable (fun x => (g' j x)^2) μ := by
  have hi : Integrable (fun x => ∑ k ∈ I, (g k x)^2) μ :=
    integrable_finsetSum _ (fun k _ => hg.integrable k)
  apply hi.mono' ((h.1 j).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),← h.eq Λ I hI]
  exact single_le_sum (f := fun k => (g' k x)^2) (fun _ _ => sq_nonneg _) hj

theorem Localization.shifts_rotated
    {H V Ω T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace Ω]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)}
    {C : CompactInput P} {μ : Measure Y} [IsProbabilityMeasure μ]
    (L : Localization C g' μ Ω T) (hr : Rotates z g g') (hg : Growth z g)
    (S : Spectra x y z) (h : ∀ i, x i 0 < y i 0) (hs : z 0 < z 1)
    (Λ : Set.range z) (I : Finset ℕ) (hI : ∀ j, j ∈ I ↔ z j = Λ.val) :
    Tendsto (fun i => (∑ j ∈ I, (y i j - x i j))/(y i 0-x i 0)) atTop
      (𝓝 (∫ a, ∑ j ∈ I, (g j a)^2 ∂μ)) := by
  have hi := hr.integrable hg (μ := μ) Λ I hI
  simp_rw [← hr.eq Λ I hI]
  rw [integral_finsetSum I hi]
  have hc := cluster_energy P S C.op_zero (ground_pos P S h) Λ.property hI
    (q := fun j => ∫ a, (g' j a)^2 ∂μ) (fun j hj =>
      L.energy_limit (ground_pos P S h) j (hi j hj))
  have ht := hc.div (ground_ratio P S h hs C.op_zero) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards with i
  exact div_div_div_cancel_right₀ (ground_pos P S h i).ne' _ _

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Atlas n R E} {A : Measure (Boundary R) → Prop}

/-- The limiting basis can be chosen after extracting the subsequence. -/
def RotatedInputs (D : Atlas n R E) (g : ℕ → Boundary R → ℝ)
    (A : Measure (Boundary R) → Prop) : Prop :=
  ∀ K : ℕ → Body, Approaches K R → (∀ i, 0 < loss D.Q (K i)) →
    ∃ (φ : ℕ → ℕ) (μ : Measure (Boundary R)), StrictMono φ ∧ IsProbabilityMeasure μ ∧ A μ ∧
      ∃ g' : ℕ → Boundary R → ℝ, Rotates (eigen R) g g' ∧
      ∃ (H V Ω T : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : MeasurableSpace Ω)
        (P : ∀ i, Pair H V (eigen (D.Q (K (φ i)))) (eigen (K (φ i))))
        (C : CompactInput P), Nonempty (Localization C g' μ Ω T)

theorem Inputs.rotated {g : ℕ → Boundary R → ℝ} (h : Inputs D g A)
    (hg : Growth (eigen R) g) : RotatedInputs D g A := by
  intro K hK hp
  obtain ⟨φ,μ,hφ,hμ,ha,hL⟩ := h K hK hp
  refine ⟨φ,μ,hφ,hμ,ha,g,⟨hg.1,?_⟩,hL⟩
  exact fun _ _ _ => ⟨LinearIsometryEquiv.refl ℝ _,fun _ => rfl⟩

theorem boundary_limits_rotated {g : ℕ → Boundary R → ℝ}
    (h : RotatedInputs D g A) (hg : Growth (eigen R) g)
    (hcont : ∀ {P : ℕ → Body} {K}, Approaches P K →
      ∀ j, Tendsto (fun i => eigen (P i) j) atTop (𝓝 (eigen K j)))
    (hs : eigen R 0 < eigen R 1) : BoundaryLimits D g A := by
  intro K hK hp
  obtain ⟨φ,μ,hφ,hμ,ha,g',hr,H,V,Ω,T,hH,iH,hV,iV,hΩ,P,C,⟨L⟩⟩ := h K hK hp
  refine ⟨φ,μ,hφ,hμ,ha,?_⟩
  exact L.shifts_rotated hr hg (spectra D (hK.subseq hφ) hcont)
    (fun i => sub_pos.mp (hp (φ i))) hs

end Polygon.Capacity
