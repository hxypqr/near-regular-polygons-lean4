import Polygon.CornerRateRefine

/-! The density of successive fans identifies the limiting length
at each point in a complementary arc. -/

noncomputable section
namespace Polygon.CornerRate.CutFans
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric Angles
variable {K : Body} {P : PlanarLaw} (D : CutFans P K)

lemma dense_start {a x b : ℝ} (hx : x ∈ D.S) (hi : x ∈ Ioo a b) :
    ∃ k i, D.start k i ∈ Ioo a b := by
  have hc : x+D.origin ∈ closure (⋃ k, range (D.F.angle k)) := by
    rw [D.F.dense]
    exact subset_closure (mem_image_of_mem _ hx)
  have hm : x+D.origin ∈ Ioo (a+D.origin) (b+D.origin) :=
    ⟨add_lt_add_left hi.1 _,add_lt_add_left hi.2 _⟩
  obtain ⟨y,hy,hy'⟩ := (_root_.mem_closure_iff.mp hc) _ isOpen_Ioo hm
  obtain ⟨k,hk⟩ := mem_iUnion.mp hy'
  obtain ⟨i,rfl⟩ := hk
  exact ⟨k,i,lt_sub_iff_add_lt.mpr hy.1, sub_lt_iff_lt_add.mpr hy.2⟩

lemma gap_ub {a b x : ℝ} (hx : x ∈ Ico 0 (2*π))
    (ha : ∃ y ∈ D.S, y ∈ Ioo a x)
    (hb : (∃ y ∈ D.S, y ∈ Ioo x b) ∨ 2*π ≤ b) : D.X x ≤ b-a := by
  obtain ⟨u,hu,hu'⟩ := ha
  obtain ⟨k,i,hi⟩ := D.dense_start hu hu'
  obtain ⟨l,hl⟩ : ∃ l, ∀ m ≥ l, D.stop m (D.label m x) ≤ b := by
    rcases hb with ⟨v,hv,hv'⟩|h
    · obtain ⟨l,j,hj⟩ := D.dense_start hv hv'
      refine ⟨l,fun m hm => ?_⟩
      obtain ⟨r,hr⟩ := D.persist hm j
      exact (D.later r hx (hj.1.trans_eq hr.symm)).trans (hr.le.trans hj.2.le)
    · exact ⟨0,fun m _ => (D.stop_le m _).trans h⟩
  obtain ⟨j,hj⟩ := D.persist (le_max_left k l) i
  have h₁ := D.earlier j hx (hj.le.trans hi.2.le)
  have h₂ := hl _ (le_max_right k l)
  refine (ciInf_le (D.bdd x) (max k l)).trans ?_
  unfold stop at h₂
  linarith [hi.1]

lemma endpoints (i) : D.a i ∈ D.S ∧ (D.a i + D.δ i ∈ D.S ∨ D.a i + D.δ i = 2*π) := by
  have hi := D.positive i
  have hr := D.right i
  have hl := D.left i
  constructor
  · rw [D.arcs]
    refine ⟨⟨hl,by linarith⟩,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hne : i ≠ j := by rintro rfl; exact (lt_irrefl _) hj.1
    have h' := Ioo_disjoint_Ioo.mp (D.disjoint i j hne)
    rw [max_eq_left hj.1.le] at h'
    exact (lt_min (by linarith) hj.2).not_ge h'
  rcases hr.eq_or_lt with h|h
  · exact Or.inr h
  left
  rw [D.arcs]
  refine ⟨⟨by linarith,h⟩,?_⟩
  intro hg
  obtain ⟨j,hj⟩ := mem_iUnion.mp hg
  have hne : i ≠ j := by rintro rfl; exact (lt_irrefl _) hj.2
  have h' := Ioo_disjoint_Ioo.mp (D.disjoint i j hne)
  rw [min_eq_left hj.2.le] at h'
  exact (max_lt (by linarith) hj.1).not_ge h'

lemma exclude (i) {y} (hy : y ∈ D.S) : y ∉ Ioo (D.a i) (D.a i + D.δ i) := by
  rw [D.arcs] at hy
  exact fun h => hy.2 (mem_iUnion.mpr ⟨i,h⟩)

lemma gap_val (i) {x} (hx : x ∈ Ioo (D.a i) (D.a i + D.δ i)) : D.X x = D.δ i := by
  have h : x ∈ Ico 0 (2*π) := ⟨(D.left i).trans hx.1.le,hx.2.trans_le (D.right i)⟩
  apply le_antisymm
  · by_contra! hc
    let ε := (D.X x - D.δ i)/3
    have he : 0 < ε := by unfold ε; linarith
    have hb : (∃ y ∈ D.S, y ∈ Ioo x (D.a i + D.δ i + ε)) ∨ 2*π ≤ D.a i + D.δ i + ε := by
      rcases (D.endpoints i).2 with hr|hr
      · exact Or.inl ⟨_,hr,hx.2,lt_add_of_pos_right _ he⟩
      · exact Or.inr (by linarith)
    have h' := D.gap_ub (a := D.a i - ε) h
      ⟨_,(D.endpoints i).1,sub_lt_self _ he,hx.1⟩ hb
    unfold ε at h'
    linarith
  apply le_ciInf
  intro k
  let j := D.label k x
  have hs : D.start k j ≤ D.a i := by
    by_contra! hc
    exact D.exclude i (D.starts k j) ⟨hc,(D.spec k h).1.trans_lt hx.2⟩
  have he : D.a i + D.δ i ≤ D.stop k j := by
    by_contra! hc
    obtain ⟨l,hl⟩ := D.successor k j (hc.trans_le (D.right i))
    apply D.exclude i (D.starts k l)
    change D.start k l ∈ _
    rw [hl]
    exact ⟨hx.1.trans (D.spec k h).2,hc⟩
  change D.δ i ≤ D.F.gap k j
  unfold stop at he
  linarith

end Polygon.CornerRate.CutFans
