import Polygon.CapacityExtract
import Polygon.CapacityRestrict
import Polygon.CapacityRotation

/-! A sufficient set of ambient PDE and geometric hypotheses for the
boundary response, prior to selecting a limiting energy measure. -/
noncomputable section
namespace Polygon.Capacity
open Clusters MeasureTheory Filter Set
open scoped Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {f : ℕ → C(Ω,ℝ)}
    {Y : Type*} [MeasurableSpace Y]

/-- Cutoffs with support separated from the limiting boundary are
eventually supported in the inner domain or outside the outer domain. -/
def OffBoundary (D : Calculus C.inclusion Ω W) (b : Y → Ω) : Prop :=
  ∀ a ∉ range b, ∃ t : D.smooth, t.val a ≠ 0 ∧
    ∀ᶠ i in atTop, ∀ v ∈ (P i).Q, D.mult t v ∈ (P i).K

theorem Moving.on_boundary (M : Moving D f) (hE : ∀ i, 0 < (P i).energy 0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : ProbabilityMeasure Ω}
    (hw : LawsConverge D hE φ μ) {b : Y → Ω} (hb : MeasurableEmbedding b)
    (hoff : OffBoundary D b) :
    (∀ᵐ a ∂(μ : Measure Ω), a ∈ range b) ∧
    IsProbabilityMeasure ((μ : Measure Ω).comap b) ∧
    Nonempty (Localization (C.subseq hφ) (fun j a => f j (b a))
      ((μ : Measure Ω).comap b) Ω D.smooth) := by
  let L := M.localization hE hφ hw
  have ha : ∀ᵐ a ∂(μ : Measure Ω), a ∈ range b := by
    apply L.support (fun i => hE (φ i))
    intro a h
    obtain ⟨t,ht,he⟩ := hoff a h
    refine ⟨t,t.val.continuous,ht,?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually he] with i hi
    let Q := P (φ i)
    exact hi (Q.missing 0) (Q.Q.smul_mem _ (Q.Q.sub_mem (Q.q_mem _) (Q.nested (Q.k_mem _))))
  exact ⟨ha,hb.isProbabilityMeasure_comap ha,⟨L.pull hb ha⟩⟩

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ} {A : Measure (Boundary R) → Prop}

/-- A common containing disk with the weak inverses, energy density and
multiplication identities. The last hypothesis only concerns the geometry
of boundary-supported weak limits of the ground-state energy densities. -/
def DiskInputs (U : Atlas n R E) (g : ℕ → Boundary R → ℝ) (A : Measure (Boundary R) → Prop) : Prop :=
  ∀ K : ℕ → Body, Approaches K R → (∀ i, 0 < loss U.Q (K i)) →
    ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧
    ∃ (H V Ω W : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : MetricSpace Ω)
      (_ : CompactSpace Ω) (_ : MeasurableSpace Ω) (_ : BorelSpace Ω)
      (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (P : ∀ i, Pair H V (eigen (U.Q (K (ψ i)))) (eigen (K (ψ i))))
      (C : CompactInput P) (D : Calculus C.inclusion Ω W)
      (f : ℕ → C(Ω,ℝ)) (b : Boundary R → Ω),
      MeasurableEmbedding b ∧ Rotates (eigen R) g (fun j a => f j (b a)) ∧
      Nonempty (Moving D f) ∧ OffBoundary D b ∧
      ∀ hE φ μ, StrictMono φ → LawsConverge D hE φ μ →
        (∀ᵐ a ∂(μ : Measure Ω), a ∈ range b) → A ((μ : Measure Ω).comap b)

theorem DiskInputs.rotated (h : DiskInputs U g A)
    (hcont : ∀ {P : ℕ → Body} {K}, Approaches P K →
      ∀ j, Tendsto (fun i => eigen (P i) j) atTop (𝓝 (eigen K j))) :
    RotatedInputs U g A := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,hΩ,cΩ,mΩ,bΩ,hW,iW,P,C,D,f,b,hb,hr,⟨M⟩,hoff,ha⟩ :=
    h K hK hp
  have S := spectra U (hK.subseq hψ) hcont
  have he := ground_pos P S (fun i => sub_pos.mp (hp (ψ i)))
  obtain ⟨φ,μ,hφ,hw⟩ := extract_law D he
  obtain ⟨hs,hμ,hL⟩ := M.on_boundary he hφ hw hb hoff
  exact ⟨ψ ∘ φ,(μ : Measure Ω).comap b,hψ.comp hφ,hμ,ha he φ μ hφ hw hs,
    _,hr,H,V,Ω,D.smooth,hH,iH,hV,iV,mΩ,(fun i => P (φ i)),C.subseq hφ,hL⟩

theorem DiskInputs.boundary_limits (h : DiskInputs U g A) (hg : Growth (eigen R) g)
    (hcont : ∀ {P : ℕ → Body} {K}, Approaches P K →
      ∀ j, Tendsto (fun i => eigen (P i) j) atTop (𝓝 (eigen K j)))
    (hs : eigen R 0 < eigen R 1) : BoundaryLimits U g A :=
  boundary_limits_rotated (h.rotated hcont) hg hcont hs

end Polygon.Capacity
