import Polygon.CapacityScalarLift
import Polygon.CapacityBoundaryGlue
import Polygon.CapacityTraceLip

/-! A Lipschitz representative of the outer mode and its trace on
the moving boundary suffice for the Dirichlet lifting. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Side OrbitMark
open scoped Topology NNReal

attribute [local instance] separable

variable {A R : Body} [CompactSpace A.pts] {P K : ℕ → Body} {n : ℕ}

omit [CompactSpace A.pts] in
lemma cutoff_lip {η G : Plane → ℝ} {C : ℝ≥0}
    (hη : Trials.Smooth η) (hG : LipschitzWith C G)
    (hzero : ∀ p ∉ interior A.pts, G p = 0) :
    ∃ M, LipschitzWith M (fun p => η p * G p) := by
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hη.cp hη.cd (by simp)
  obtain ⟨E,hE⟩ := lip_product_compact A hD hG
  have he : EqOn (fun p => η p * G p) (fun _ => 0) (frontier A.pts) := by
    intro p hp
    change η p * G p = 0
    rw [hzero p hp.2,mul_zero]
  have hz : LipschitzWith 0 (fun _ : Plane => (0:ℝ)) := LipschitzWith.of_dist_le_mul (by simp)
  obtain ⟨l,hl,hi,ho⟩ := glue_on hE hz.lipschitzOnWith he
  have heq : (fun p => η p * G p) = l := by
    funext p
    by_cases hp : p ∈ A.pts
    · exact (hi hp).symm
    rw [hzero _ (fun h => hp (interior_subset h)),mul_zero]
    exact (ho hp).symm
  rw [heq]
  exact ⟨_,hl⟩

def ExteriorLift (S : Family A R P K) (u : ℕ → C(A.pts,ℝ)) (f : ℕ → ℝ → ℝ)
    (c v : ℕ → Plane) (a b h : ℝ) : Prop :=
  ∃ r d L : ℝ, 0 < r ∧ r < edge ∧ 0 < d ∧ d ≤ L ∧ ∀ᶠ i in atTop,
    let I := aligned (K i) R
    ∃ (U : ℝ → ℝ → ℝ) (η : Plane → ℝ) (G : Plane → ℝ) (C : ℝ≥0),
      Reflected U r d L ∧ Trials.Smooth η ∧
      (∀ p ∈ A.pts, η p = (u i ((model A).e p))^2) ∧
      (∀ p ∈ I.pts, |η p| ≤ L ∧ ‖Strict.grad η p‖ ≤ L) ∧
      (∀ p ∈ interior (S.outer i).pts, p ∉ I.pts → p ∉ cut (c i) (v i) I a b h →
        u i ((model A).e p) = 0) ∧
      (∀ᵐ p ∂volume, G p = inclusion A ((S.spaces.pair i).outerMode 0) p) ∧
      LipschitzWith C G ∧ (∀ p ∉ interior A.pts, G p = 0) ∧
      (∀ y, frame (c i) (v i) y ∈ interior I.pts →
        frame (c i) (v i) y ∈ tsupport η → y ∈ box r d) ∧
      ∀ p ∈ frontier I.pts, η p ≠ 0 →
        let x := axialCoord (c i) (v i) p
        x ∈ Metric.ball edge r ∧ G p = U x (f i x)

theorem ExteriorLift.scalar {S : Family A R P K} {u : ℕ → C(A.pts,ℝ)}
    {F : Frames n R K} {j : Fin n} {a b h : ℝ}
    (H : ExteriorLift S u (fun k => height (F.bodies j k)) (F.c j) (F.v j) a b h) :
    ScalarLift S u (fun k => height (F.bodies j k)) (F.c j) (F.v j) a b h := by
  obtain ⟨r,d,L,hr,hre,hd,hL,hl⟩ := H
  refine ⟨r,d,L,hr,hre,hd,hL,?_⟩
  filter_upwards [hl,F.support j,(F.sections j).extend_trace hr hre hd hL] with i hi hv ht
  let I := aligned (K i) R
  obtain ⟨U,η,G,C,hU,hη,he,hg,hs,hmode,hC,hout,hcut,hb⟩ := hi
  obtain ⟨z,D,hz,hzt⟩ := ht U hU
  obtain ⟨Dη,hh⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hη.cp hη.cd (by simp)
  obtain ⟨M,hin⟩ := lip_product_compact I hh (hz.comp (coord_lip (F.c j i) hv.2.1))
  obtain ⟨N,hex⟩ := cutoff_lip hη hC hout
  have hmatch : EqOn (fun p => η p * z (axialCoord (F.c j i) (F.v j i) p))
      (fun p => η p * G p) (frontier I.pts) := by
    intro p hp
    change η p * z (axialCoord (F.c j i) (F.v j i) p) = η p * G p
    by_cases h : η p = 0
    · rw [h,zero_mul,zero_mul]
    obtain ⟨hx,hx'⟩ := hb p hp h
    rw [hzt hx,hx']
    rfl
  obtain ⟨l,hl',hi',ho'⟩ := glue_on hin hex.lipschitzOnWith hmatch
  refine ⟨U,η,l,z,_,D,hU,hη,he,hg,hs,?_,hl',?_,hcut,hz,hzt,
    fun _ hp => hi' (interior_subset hp)⟩
  · filter_upwards [hmode] with p hp
    intro hn
    have h₁ : l p = η p * G p := ho' hn
    rw [h₁,← hp]
    by_cases ha : p ∈ A.pts
    · rw [he p ha]
    rw [hout p (fun h => ha (interior_subset h)),mul_zero,mul_zero]
  intro p hp
  have hn : p ∉ I.pts := fun h => hp ((S.k i).inside h)
  have h₁ : l p = η p * G p := ho' hn
  rw [h₁,hout p (fun h => hp (interior_subset h)),mul_zero]

end Polygon.Capacity.Dirichlet
