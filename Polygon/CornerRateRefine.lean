import Polygon.CornerRateUniform

/-! Refining a fan shrinks each angular interval containing a fixed
point. The largest gap of the first fan bounds every subsequent one. -/

noncomputable section
namespace Polygon.CornerRate.CutFans
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric Angles
variable {K : Body} {P : PlanarLaw} (D : CutFans P K)

lemma persist {k l : ℕ} (hkl : k ≤ l) (i) :
    ∃ j, D.start l j = D.start k i := by
  obtain ⟨j,hj⟩ := D.F.nested hkl (mem_range_self (f := D.F.angle k) i)
  exact ⟨j,congrArg (fun a => a-D.origin) hj⟩

lemma earlier {k} (i) {x} (hx : x ∈ Ico 0 (2*π)) (hi : D.start k i ≤ x) :
    D.start k i ≤ D.start k (D.label k x) := by
  by_contra! h
  exact (D.spec k hx).2.not_ge ((D.separate k _ _ (ne_of_apply_ne (D.start k) h.ne) h.le).trans hi)

lemma later {k} (i) {x} (hx : x ∈ Ico 0 (2*π)) (hi : x < D.start k i) :
    D.stop k (D.label k x) ≤ D.start k i := by
  have h := (D.spec k hx).1.trans_lt hi
  exact D.separate k _ _ (ne_of_apply_ne (D.start k) h.ne) h.le

lemma shrink {x} (hx : x ∈ Ico 0 (2*π)) :
    Antitone (fun k => D.F.gap k (D.label k x)) := by
  intro k l hkl
  obtain ⟨i,hi⟩ := D.persist hkl (D.label k x)
  have h₁ := D.earlier i hx (hi.le.trans (D.spec k hx).1)
  rw [hi] at h₁
  have h₂ : D.stop l (D.label l x) ≤ D.stop k (D.label k x) := by
    rcases (D.stop_le k (D.label k x)).eq_or_lt with h|h
    · rw [h]
      exact D.stop_le _ _
    obtain ⟨j,hj⟩ := D.successor k _ h
    obtain ⟨r,hr⟩ := D.persist hkl j
    rw [← hj,← hr]
    exact D.later r hx ((D.spec k hx).2.trans_eq (hr.trans hj).symm)
  unfold stop at h₂
  dsimp only
  linarith

lemma largest : ∃ i, ∀ j, D.F.gap 0 j ≤ D.F.gap 0 i := by
  haveI := (D.F.order 0).nonempty
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (D.F.gap 0) Finset.univ_nonempty
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

def maxGap := D.F.gap 0 D.largest.choose

lemma bound : D.maxGap < π := ((D.F.order 0).gap _).2

lemma lengths_le (k i) : D.F.gap k i ≤ D.maxGap := by
  have hs : D.start k i ∈ D.label k ⁻¹' {i} ∩ Ico 0 (2*π) := by
    rw [D.preimage]
    exact ⟨le_rfl,D.longer k i⟩
  have h := D.shrink hs.2 (Nat.zero_le k)
  dsimp only at h
  rw [show D.label k (D.start k i) = i from hs.1] at h
  exact h.trans (D.largest.choose_spec _)

def X (x : ℝ) := ⨅ k, D.F.gap k (D.label k x)

lemma bdd (x : ℝ) : BddBelow (range (fun k => D.F.gap k (D.label k x))) := by
  refine ⟨0,?_⟩
  rintro _ ⟨k,rfl⟩
  exact ((D.F.order k).gap _).1.le

lemma limit : ∀ᵐ x ∂uniformAngle, Tendsto (fun k => D.F.gap k (D.label k x)) atTop (𝓝 (D.X x)) :=
  uniformAngle_ae.mono fun x hx => tendsto_atTop_ciInf (D.shrink hx) (D.bdd x)

end Polygon.CornerRate.CutFans
