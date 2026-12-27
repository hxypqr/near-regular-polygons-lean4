import Polygon.OrbitSquareDimensionRows
import Polygon.OrbitLowTriangle
import Polygon.OrbitTransferTail

/-! # Calculus for rows in the indecomposable quotient -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad
open Filter Topology Finset

variable {ι : Type} [Fintype ι]

def HasRow (A : Invariants 4 ι) (f : Slice → ℝ) (a : ℝ) (r : Row ι) : Prop :=
  ∃ F : (ι → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧ F 0 = a ∧ HasFDerivAt F r 0 ∧
    ∀ᶠ x in 𝓝 (0 : Slice), f x = F (coords A.p x)

namespace HasRow

variable {A : Invariants 4 ι} {f g : Slice → ℝ} {a b : ℝ} {r s : Row ι}

theorem analytic (hf : HasRow A f a r) : AnalyticAt ℝ f 0 := by
  obtain ⟨F,hF,_,_,he⟩ := hf
  obtain ⟨_,_,h,_,_⟩ := coords_expansion A.generates.1 A.degrees
  have ha : AnalyticAt ℝ F (coords A.p 0) := by rw [coords_zero]; exact hF
  exact (ha.comp h.analyticAt).congr (he.mono fun _ e => e.symm)

theorem projected (hf : HasRow A f a r) :
    A.projection.project (Wave.jet 4 f) = r := by
  obtain ⟨P,hP⟩ := hf.analytic
  obtain ⟨F,hF,_,hd,he⟩ := hf
  rw [show Wave.jet 4 f = jet 4 P from Transfer.jet_eq (E:=Slice) (f:=f) (P:=P) hP 4]
  exact (A.projection.derivative A.generates.1 A.degrees hP hF he).hasFDerivAt.unique hd

theorem geom (hf : HasRow A f a r) {D : Directions Slice ι 4} (hD : Low.Computes A D) :
    Low.geom D (fun i t => f (t • D.dir i)) = r := by
  obtain ⟨P,hP⟩ := hf.analytic
  rw [← hf.projected,show Wave.jet 4 f = jet 4 P from Transfer.jet_eq (E:=Slice) (f:=f) (P:=P) hP 4,hD]
  unfold Low.geom Directions.row
  exact sum_congr rfl fun i _ => congrArg (fun t : ℝ => t • D.weight i)
    (line_coeff (V:=Slice) (f:=f) (P:=P) hP (D.order i) (D.dir i))

theorem congr (hf : HasRow A f a r) (e : g =ᶠ[𝓝 0] f) : HasRow A g a r := by
  obtain ⟨F,hF,h₀,hd,he⟩ := hf
  exact ⟨F,hF,h₀,hd,(e.and he).mono fun _ h => h.1.trans h.2⟩

theorem const (A : Invariants 4 ι) (a : ℝ) : HasRow A (fun _ => a) a 0 :=
  ⟨fun _ => a,analyticAt_const,rfl,hasFDerivAt_const _ _,Eventually.of_forall fun _ => rfl⟩

theorem add (hf : HasRow A f a r) (hg : HasRow A g b s) :
    HasRow A (fun x => f x + g x) (a+b) (r+s) := by
  obtain ⟨F,hF,h₀,dF,eF⟩ := hf
  obtain ⟨G,hG,h₁,dG,eG⟩ := hg
  refine ⟨F+G,hF.add hG,by rw [Pi.add_apply,h₀,h₁],dF.add dG,?_⟩
  filter_upwards [eF,eG] with x ex ey
  rw [Pi.add_apply,ex,ey]

theorem sub (hf : HasRow A f a r) (hg : HasRow A g b s) :
    HasRow A (fun x => f x - g x) (a-b) (r-s) := by
  obtain ⟨F,hF,h₀,dF,eF⟩ := hf
  obtain ⟨G,hG,h₁,dG,eG⟩ := hg
  refine ⟨F-G,hF.sub hG,by rw [Pi.sub_apply,h₀,h₁],dF.sub dG,?_⟩
  filter_upwards [eF,eG] with x ex ey
  rw [Pi.sub_apply,ex,ey]

theorem mul (hf : HasRow A f a r) (hg : HasRow A g b s) :
    HasRow A (fun x => f x * g x) (a*b) (a • s + b • r) := by
  obtain ⟨F,hF,h₀,dF,eF⟩ := hf
  obtain ⟨G,hG,h₁,dG,eG⟩ := hg
  refine ⟨F*G,hF.mul hG,by rw [Pi.mul_apply,h₀,h₁],by rw [← h₀,← h₁]; exact dF.mul dG,?_⟩
  filter_upwards [eF,eG] with x ex ey
  rw [Pi.mul_apply,ex,ey]

theorem sq (hf : HasRow A f a r) :
    HasRow A (fun x => f x ^ 2) (a^2) (a • r + a • r) := by
  simp only [pow_two]
  exact hf.mul hf

theorem scale (c : ℝ) (hf : HasRow A f a r) :
    HasRow A (fun x => c * f x) (c*a) (c • r) := by
  simpa only [smul_zero,add_zero] using (const A c).mul hf

theorem div_one (hf : HasRow A f 0 r) (hg : HasRow A g 1 s) :
    HasRow A (fun x => f x / g x) 0 r := by
  obtain ⟨F,hF,h₀,dF,eF⟩ := hf
  obtain ⟨G,hG,h₁,_,eG⟩ := hg
  have hne : G 0 ≠ 0 := h₁.trans_ne one_ne_zero
  refine ⟨F/G,hF.div hG hne,by simp [h₀],?_,?_⟩
  · rw [div_eq_mul_inv]
    simpa only [h₀,Pi.inv_apply,h₁,inv_one,zero_smul,one_smul,zero_add] using
      dF.mul (hG.inv hne).differentiableAt.hasFDerivAt
  · filter_upwards [eF,eG] with x ex ey
    rw [Pi.div_apply,ex,ey]

theorem polynomial (A : Invariants 4 ι) (hf : f ∈ Algebra.adjoin ℝ (Set.range A.p)) :
    HasRow A f (f 0) (A.projection.project f) := by
  induction hf using Algebra.adjoin_induction with
  | mem _ ha =>
    obtain ⟨i,rfl⟩ := ha
    let L : Row ι := ContinuousLinearMap.proj i
    have e : A.projection.project (A.p i) = L := by
      have h := A.projection.linear L
      change A.projection.project (A.p i - fun _ => A.p i 0) = L at h
      rwa [map_sub,A.projection.constant,sub_zero] at h
    rw [e]
    refine ⟨fun x => L x + A.p i 0,(L.analyticAt 0).add analyticAt_const,
      by simp,L.hasFDerivAt.add_const _,Eventually.of_forall fun x => ?_⟩
    exact (sub_add_cancel _ _).symm
  | algebraMap c =>
    change HasRow A (fun _ => c) c (A.projection.project (fun _ => c))
    rw [A.projection.constant]
    exact const A c
  | add _ _ _ _ h k => rw [map_add]; exact h.add k
  | mul _ _ h₁ h₂ h k => rw [Tri.projected_mul A.projection h₁ h₂]; exact h.mul k

end HasRow
end OrbitFactor.Quad
end Polygon
