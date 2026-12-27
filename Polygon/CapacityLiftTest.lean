import Polygon.CapacitySmoothLocalized

/-! A scalar lifting of the outer mode agrees with its localized
exterior values. The test, principal field and product remainder
are recovered inside the Dirichlet model. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Side OrbitMark
open scoped Topology

attribute [local instance] separable

variable {A R : Body} [CompactSpace A.pts] {P K : ℕ → Body} {n : ℕ}

def mask (K : Body) : Restriction K := Classical.choice (restriction K)

def Lift (S : Family A R P K) (u : ℕ → C(A.pts,ℝ)) (f : ℕ → ℝ → ℝ)
    (c v : ℕ → Plane) (a b h : ℝ) : Prop :=
  ∃ r d L : ℝ, 0 < r ∧ r < edge ∧ 0 < d ∧ d ≤ L ∧ ∀ᶠ i in atTop,
    let I := aligned (K i) R
    ∃ (U : ℝ → ℝ → ℝ) (η : Plane → ℝ) (l : space A),
      Reflected U r d L ∧ Trials.Smooth η ∧
      (∀ p ∈ A.pts, η p = (u i ((model A).e p))^2) ∧
      (∀ p ∈ I.pts, ‖Strict.grad η p‖ ≤ L) ∧
      (∀ p ∈ interior (S.outer i).pts, p ∉ I.pts → p ∉ cut (c i) (v i) I a b h →
        u i ((model A).e p) = 0) ∧
      (∀ᵐ p ∂volume, p ∉ I.pts → inclusion A l p =
        (u i ((model A).e p))^2 * inclusion A ((S.spaces.pair i).outerMode 0) p) ∧
      Columns ((mask I).op l.val) (c i) (v i) (Side.trace U (f i)) r d L

lemma diff_mem {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : ℕ → ℝ} (W : Pair H V x y) (j : ℕ) :
    W.outerMode j - W.missing j ∈ W.K := by
  rw [Pair.outerMode,Pair.missing,smul_sub,sub_sub_cancel]
  exact W.K.smul_mem _ (W.k_mem _)

omit [CompactSpace A.pts] in
lemma Family.mode_difference (S : Family A R P K) (i : ℕ) :
    (S.spaces.pair i).outerMode 0 - (S.spaces.pair i).missing 0 ∈
      domain A (aligned (K i) R) := diff_mem (S.spaces.pair i) 0

omit [CompactSpace A.pts] in
lemma Family.missing_mem (S : Family A R P K) (i : ℕ) :
    (S.spaces.pair i).missing 0 ∈ domain A (S.outer i) := by
  let W := S.spaces.pair i
  change W.missing 0 ∈ W.Q
  exact W.Q.smul_mem _ (W.Q.sub_mem (W.q_mem _) (W.nested (W.k_mem _)))

theorem Lift.test {S : Family A R P K} {u : ℕ → C(A.pts,ℝ)} {f : ℕ → ℝ → ℝ}
    {c v : ℕ → Plane} {a b h : ℝ} (H : Lift S u f c v a b h) :
    LocalTest (C := S.spaces.data) (model A).calculus (model A).e u f c v
      (fun k => aligned (K k) R) a b h := by
  obtain ⟨r,d,L,hr,hre,hd,hL,hl⟩ := H
  refine ⟨r,d,L,hr,hre,hd,hL,?_⟩
  filter_upwards [hl] with i hi
  obtain ⟨U,η,l,hU,hη,he,hg,hs,hv,hc⟩ := hi
  obtain ⟨w,hw,g,hp,ht⟩ := smooth_localized_test (S.k i).inside (mask _) (model A)
    (u := u i) (s := cut (c i) (v i) (aligned (K i) R) a b h) (S.mode_difference i)
    (S.missing_mem i) hη he hg hs hv (hd.le.trans hL)
  exact ⟨U,hU,w,hw,g,_,hp,hc,ht⟩

end Polygon.Capacity.Dirichlet
