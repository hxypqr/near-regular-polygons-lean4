import Polygon.OrbitHexRows

/-! # Homogeneous support of the projected ray powers

An order-k moment can use only degree-k generators. Verification
of a block frame is thus reduced to checking a finite list of
coordinate projections, with no quantification over covectors. -/
noncomputable section
namespace Polygon
namespace OrbitFactor
open Module Finset Filter Topology OrbitMetric OrbitMark

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]
    (A : Invariants n ι) (d : ι → ℕ)

def Grading : Prop := ∀ i (r : ℝ) x, A.p i (r • x) = r^(d i) * A.p i x

theorem has_grading : ∃ e : ι → ℕ, Grading A e ∧ ∀ i, e i ≤ n := by
  choose e he hd using A.degrees
  exact ⟨e,hd,he⟩

lemma graded_expansion (hd : Grading A d) :
    ∃ P : FormalMultilinearSeries ℝ ↥(space n) (ι → ℝ),
      HasFPowerSeriesAt (coords A.p) P 0 ∧ ∀ k x i, P k (fun _ => x) i =
        if k = d i then coords A.p x i else 0 := by
  have hf (i : ι) : ∃ Q : FormalMultilinearSeries ℝ ↥(space n) ℝ,
      HasFPowerSeriesAt (fun x => coords A.p x i) Q 0 :=
    (analytic_poly (A.generates.1 i)).sub analyticAt_const
  choose Q hQ using hf
  refine ⟨FormalMultilinearSeries.pi Q,HasFPowerSeriesAt.pi hQ,?_⟩
  intro k x i
  refine diag_homogeneous (d:=d i) (hQ i) ?_ k x
  intro r z
  have h₀ := hd i r 0
  rw [smul_zero] at h₀
  unfold coords
  rw [hd i r z,mul_sub,← h₀]

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G] [Fintype G]
    {ρ : G →* (V →ₗ[ℝ] V)} {p : ι → V → ℝ}

omit [FiniteDimensional ℝ V] in
set_option maxHeartbeats 500000 in
theorem Projection.homogeneous (J : Projection p) {k : ℕ} (hk : 0 < k)
    (T : Submodule ℝ (Row ι)) (hT : ∀ i, d i = k → ContinuousLinearMap.proj i ∈ T)
    (P : FormalMultilinearSeries ℝ V (ι → ℝ)) (hP : HasFPowerSeriesAt (coords p) P 0)
    (hc : ∀ j x i, P j (fun _ => x) i = if j = d i then coords p x i else 0)
    (f : V → ℝ) (hh : ∀ r : ℝ, ∀ x, f (r • x) = r^k * f x)
    (F : (ι → ℝ) → ℝ) (hF : AnalyticAt ℝ F 0)
    (he : ∀ᶠ x in 𝓝 (0:V), f x = F (coords p x)) : J.project f ∈ T := by
  classical
  obtain ⟨Q,hQ⟩ := hF
  have hQ' : HasFPowerSeriesAt F Q (coords p 0) := by rw [coords_zero];exact hQ
  have hr : HasFPowerSeriesAt f (Q.comp P) 0 := (hQ'.comp hP).congr (he.mono fun _ h => h.symm)
  have h₁ : J.project f = J.project (fun x => Q 1 (fun _ => P k (fun _ => x))) := by
    have heq : f = fun x => Q.comp P k (fun _ => x) := by
      ext x
      exact ((diag_homogeneous hr hh k x).trans (if_pos rfl)).symm
    rw [heq,J.term (P:=P) (d:=d) hc Q hk]
  let B := continuousMultilinearCurryFin1 ℝ (ι → ℝ) ℝ (Q 1)
  have h₂ : (fun x => Q 1 (fun _ => P k (fun _ => x))) =
      ∑ i, B (Pi.single i 1) • (fun x => P k (fun _ => x) i) := by
    ext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact row_expansion B (P k (fun _ => x))
  rw [h₁,h₂,map_sum]
  refine T.sum_mem (fun i _ => ?_)
  rw [map_smul]
  apply T.smul_mem
  by_cases h : d i = k
  · have hi : (fun x => P k (fun _ => x) i) =
        fun x => (ContinuousLinearMap.proj i : Row ι) (coords p x) := by
      ext x
      exact (hc k x i).trans (if_pos h.symm)
    rw [hi,J.linear]
    exact hT i h
  · have hi : (fun x => P k (fun _ => x) i) = 0 := by
      ext x
      exact (hc k x i).trans (if_neg (Ne.symm h))
    rw [hi,map_zero]
    exact T.zero_mem

set_option maxHeartbeats 500000 in
theorem Projection.packet_mem (J : Projection p) {k : ℕ} (hk : 0 < k)
    (T : Submodule ℝ (Row ι)) (hT : ∀ i, d i = k → ContinuousLinearMap.proj i ∈ T)
    (P : FormalMultilinearSeries ℝ V (ι → ℝ)) (hP : HasFPowerSeriesAt (coords p) P 0)
    (hc : ∀ j x i, P j (fun _ => x) i = if j = d i then coords p x i else 0)
    (hp : Generates ρ p) (hinv : ∀ i g x, p i (ρ g x) = p i x)
    (ξ : Dual ℝ V) : J.project (packet ρ k ξ) ∈ T := by
  have ha : AnalyticAt ℝ (packet ρ k ξ) 0 := analytic_poly (packet_poly ρ k ξ)
  obtain ⟨F,hF,he⟩ := factor hp hinv ha
    (fun g => Eventually.of_forall (packet_inv ρ k ξ g))
  refine J.homogeneous d hk T hT P hP hc _ ?_ F hF he
  intro r x
  simp only [packet_apply,map_smul,smul_eq_mul,mul_pow,mul_sum]

theorem graded_support (hd : Grading A d) {k : ℕ} (hk : 0 < k)
    (T : Submodule ℝ (Row ι)) (hT : ∀ i, d i = k → ContinuousLinearMap.proj i ∈ T)
    (ξ : Dual ℝ ↥(space n)) :
    A.presentationMap.project (Wave.power k ξ) ∈ T := by
  rw [A.presentationMap_project,LinearMap.comp_apply,reynolds,LinearMap.smul_apply,map_smul]
  obtain ⟨P,hP,hc⟩ := graded_expansion A d hd
  exact T.smul_mem _ (A.projection.packet_mem d hk T hT P hP hc A.generates A.invariant ξ)

open Hexagon in
def graded_frame (hd : Grading A d)
    (u v : ∀ i, Fin (width i) → Row ι)
    (h : ∀ i j, d j = i.val+1 → ContinuousLinearMap.proj j ∈
      Submodule.span ℝ (Set.range (u i) ∪ Set.range (v i))) :
    Hexagon.Frame A.presentationMap where
  realPart := u
  imagPart := v
  covers i := graded_support A d hd (Nat.succ_pos i.val) _ (h i)

end OrbitFactor
end Polygon
