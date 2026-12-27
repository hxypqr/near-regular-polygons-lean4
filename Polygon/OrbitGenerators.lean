import Polygon.OrbitVertices

/-! # Reading marked vertices from polynomial coordinates

Linear readouts of the generator values imply recovery of every polynomial
invariant. This supplies the original qualitative orbit slice. Applying
the recovery to squared norm also forces smallness of the marking.
-/

noncomputable section
namespace Polygon
namespace Orbit
open Filter Topology Metric

variable {n : ℕ} {R : Body} {G V E ι : Type}
  [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : G →* (V →ₗ[ℝ] V)} {D : Atlas n R E}

/-- The atlas reads the given list of polynomial generators in linear
coordinates, up to their values at zero. -/
structure Coordinates (ρ : G →* (V →ₗ[ℝ] V)) (D : Atlas n R E) (ι : Type)
    extends Marking n R ρ where
  p : ι → V → ℝ
  read : ι → E →L[ℝ] ℝ
  values : ∀ i P, NGon n P → gap P R < r → p i (mark P) = p i 0 + read i (D.p P)

namespace Coordinates
variable (A : Coordinates ρ D ι)

theorem factor {F : V → ℝ} (hf : F ∈ Algebra.adjoin ℝ (Set.range A.p)) :
    ∃ q : E → ℝ, Continuous q ∧ q 0 = F 0 ∧
      ∀ P, NGon n P → gap P R < A.r → F (A.mark P) = q (D.p P) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨fun z => A.p i 0 + A.read i z,continuous_const.add (A.read i).continuous,
      by simp,A.values i⟩
  | algebraMap r => exact ⟨fun _ => r,continuous_const,rfl,fun _ _ _ => rfl⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨q,hq,hq',hq''⟩ := ha
    obtain ⟨u,hu,hu',hu''⟩ := hb
    exact ⟨fun z => q z + u z,hq.add hu,congrArg₂ (·+·) hq' hu',
      fun P hp hr => congrArg₂ (·+·) (hq'' P hp hr) (hu'' P hp hr)⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨q,hq,hq',hq''⟩ := ha
    obtain ⟨u,hu,hu',hu''⟩ := hb
    exact ⟨fun z => q z * u z,hq.mul hu,congrArg₂ (·*·) hq' hu',
      fun P hp hr => congrArg₂ (·*·) (hq'' P hp hr) (hu'' P hp hr)⟩

variable [Fintype G]

def slice (hp : OrbitMetric.Generates ρ A.p) : Slice ρ D where
  r := A.r
  pos := A.pos
  mark := A.mark
  isometry := fun _ _ hP hQ hp hq g => A.toMarking.congruent hP hQ hp hq g
  invariants := by
    intro F hF h
    obtain ⟨q,_,_,hq⟩ := A.factor (hp.2 F hF h)
    exact ⟨q,hq⟩

variable [FiniteDimensional ℝ V]

private theorem norm_poly : (fun x : V => ‖x‖^2) ∈ polys V := by
  let b := stdOrthonormalBasis ℝ V
  have h : (∑ i, (⇑(innerₗ V (b i)) : V → ℝ)^2) ∈ polys V :=
    (polys V).sum_mem fun i _ => (polys V).pow_mem
      (Algebra.subset_adjoin (Set.mem_range_self (innerₗ V (b i)))) _
  convert h using 1
  funext x
  simp only [Finset.sum_apply,Pi.pow_apply]
  change ‖x‖^2 = ∑ i, (inner ℝ (b i) x)^2
  simpa only [Real.norm_eq_abs,sq_abs] using (b.sum_sq_norm_inner_right x).symm

omit [Fintype G] in
theorem small (hp : OrbitMetric.Generates ρ A.p) (ho : OrbitMetric.Orthogonal ρ) :
    ∃ r > 0, r ≤ A.r ∧ ∀ P, NGon n P → gap P R < r → ‖A.mark P‖ ≤ 1/2 := by
  have h : (fun x : V => ‖x‖^2) ∈ Algebra.adjoin ℝ (Set.range A.p) :=
    hp.2 _ norm_poly (fun g x => congrArg (·^2) (ho g x))
  obtain ⟨q,hq,h₀,he⟩ := A.factor h
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at h₀
  by_contra! hbad
  choose P hP hr hm using fun i : ℕ =>
    hbad (min (step i) A.r) (lt_min (step_pos i) A.pos) (min_le_right _ _)
  have ht := D.center hP (approaches_of_lt fun i => (lt_min_iff.mp (hr i)).1)
  have hu := (hq.tendsto 0).comp ht
  rw [h₀] at hu
  obtain ⟨i,hi⟩ := (hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).exists
  change q (D.p (P i)) < 1/4 at hi
  rw [← he _ (hP i) (lt_min_iff.mp (hr i)).2] at hi
  nlinarith [hm i]

variable [Fintype ι]

omit [Fintype G] [FiniteDimensional ℝ V] in
theorem gap_bound :
    ∃ C > 0, ∀ P Q, NGon n P → NGon n Q → gap P R < A.r → gap Q R < A.r →
      OrbitMetric.gap A.p (A.mark Q) (A.mark P) ≤ C * ‖D.p Q - D.p P‖ := by
  let C := (∑ i, ‖A.read i‖) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ =>
    norm_nonneg _) one_pos
  refine ⟨C,hC,fun P Q hP hQ h₁ h₂ => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (norm_nonneg _))).mpr
  intro i
  rw [A.values i Q hQ h₂,A.values i P hP h₁,add_sub_add_left_eq_sub,← map_sub]
  exact ((A.read i).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f := fun j => ‖A.read j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))

/-- Polygon-to-polygon comparison from the linear vertex model and
algebraic generator data. -/
theorem comparison (hc : Fintype.card G = 2*n) (ho : OrbitMetric.Orthogonal ρ)
    (hp : OrbitMetric.Generates ρ A.p) (hi : ∀ i g z, A.p i (ρ g z) = A.p i z)
    (hd : OrbitMetric.Degrees A.p n) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ P Q, NGon n P → NGon n Q → gap P R < r → gap Q R < r →
        ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) Q.pts ≤
          C * ‖D.p Q - D.p P‖ ^ (1 / (n:ℝ)) := by
  obtain ⟨r,hr,hr',hsmall⟩ := A.small hp ho
  obtain ⟨M,hM,h⟩ := OrbitMetric.generator_stability ρ A.p hc ho hp hi hd
  obtain ⟨L,hL,hl⟩ := A.gap_bound
  have hn : 0 < n := by have := Fintype.card_pos (α := G);omega
  refine ⟨r,A.toMarking.bound * (M*L)^(1/(n:ℝ)),hr,
    mul_pos A.toMarking.bound_pos (by positivity),?_⟩
  intro P Q hP hQ h₁ h₂
  obtain ⟨g,hg⟩ := h _ _ (hsmall Q hQ h₂) (hsmall P hP h₁)
  have h₃ := h₁.trans_le hr'
  have h₄ := h₂.trans_le hr'
  obtain ⟨e,he⟩ := A.toMarking.fit hP hQ h₃ h₄ g
  refine ⟨e,he.trans ?_⟩
  have hu := hg.trans (mul_le_mul_of_nonneg_left (hl P Q hP hQ h₃ h₄) hM.le)
  rw [← mul_assoc] at hu
  have he' := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) n) hu
    (by positivity : 0 ≤ (1/(n:ℝ)))
  rw [Real.mul_rpow (mul_nonneg hM.le hL.le) (norm_nonneg _),one_div,
    Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne'] at he'
  rw [mul_assoc,one_div]
  exact mul_le_mul_of_nonneg_left he' A.toMarking.bound_pos.le

end Coordinates
end Orbit
end Polygon
