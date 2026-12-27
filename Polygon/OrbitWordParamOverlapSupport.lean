import Polygon.OrbitWordParamModeOverlap

/-! # Physical supports of the overlap sources including wall pieces -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Spectral CornerRate.Kernel Capacity.Dirichlet
open scoped InnerProductSpace ContDiff

namespace DirichletMode

variable {K : Body} {a : Step} {χ : Plane → ℝ}

def supported (K : Body) (s : Set Plane) (f : Strict.Scalar) : Prop :=
  ∀ᵐ x ∂volume, x ∈ interior K.pts → x ∉ s → f x = 0

theorem project_empty {f : Strict.Scalar} (hs : supported K ∅ f) : project K f = 0 := by
  apply ext_modes
  intro j
  rw [projection,inner_zero_right,L2.inner_def]
  have h : (fun p => ⟪(modePair K j).1 p,f p⟫_ℝ) =ᵐ[volume] (fun _ => (0:ℝ)) := by
    filter_upwards [modePair_ae K j,hs] with p hp h
    by_cases hx : p ∈ interior K.pts
    · rw [h hx (Set.notMem_empty _),inner_zero_right]
    rw [hp,pointMode_outside K j hx,inner_zero_left]
  rw [integral_congr_ae h,integral_zero,Complex.ofReal_zero]

/-- A projected source can be tested against local operators using
the support of its whole-plane representative in the physical domain. -/
def agree (K : Body) (s : Set Plane) (A B : Tail.Operators (Mass K)) : Prop :=
  ∀ f : Strict.Scalar, supported K s f → A (project K f) = B (project K f)

lemma grad_lap_const {x : Plane} {c : ℝ} (h : χ =ᶠ[𝓝 x] fun _ => c) :
    Strict.grad χ x = 0 ∧ Strict.lap χ x = 0 := by
  have hd (i : Fin 2) : Strict.D i χ =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [Strict.D,hy.fderiv_eq]
    simp
  constructor
  · rw [Strict.grad,h.fderiv_eq]
    simp
  simp only [Strict.lap,Pi.add_apply]
  have hh (i : Fin 2) : Strict.D i (Strict.D i χ) x = 0 := by
    rw [Strict.D,(hd i).fderiv_eq]
    simp
  rw [hh,hh,add_zero]

namespace Partition
variable (P : Partition K a) (j : ℕ)

/-- A one-sided overlap. Only the transition region of the first cutoff
meeting the nonzero region of the second can contribute. -/
def overlap (i k : Fin a.count) : Set Plane :=
  {x | x ∈ interior K.pts ∧ P.χ k x ≠ 0 ∧ ¬∃ c : ℝ, P.χ i =ᶠ[𝓝 x] fun _ => c}

def physical (i k : Fin a.count) : Strict.Scalar :=
  (P.cut k).mul.scalar ((P.cut i).source (modePair K j))

theorem physical_supported (i k : Fin a.count) :
    supported K (P.overlap i k) (P.physical j i k) := by
  filter_upwards [(P.cut k).mul.scalar_eq ((P.cut i).source (modePair K j)),
    (P.cut i).source_ae (modePair K j)] with x hx hs hi ho
  rw [physical,hx,hs]
  by_cases h : P.χ k x = 0
  · rw [h,zero_mul]
  obtain ⟨c,hc⟩ := not_not.mp (show ¬ ¬ ∃ c : ℝ, P.χ i =ᶠ[𝓝 x] fun _ => c from
    fun hn => ho ⟨hi,h,hn⟩)
  obtain ⟨hg,hl⟩ := grad_lap_const hc
  rw [hg,hl,inner_zero_left,mul_zero,zero_mul,sub_zero,mul_zero]

theorem on_overlap {i k : Fin a.count} {A B : Tail.Operators (Mass K)}
    (h : agree K (P.overlap i k) A B) :
    A (P.fragment j i k) = B (P.fragment j i k) :=
  h _ (P.physical_supported j i k)

theorem disjoint {i k : Fin a.count} (h : P.overlap i k = ∅) :
    P.fragment j i k = 0 :=
  project_empty (h ▸ P.physical_supported j i k)

end Partition

end DirichletMode

end Polygon.Transfer.NormalForm
