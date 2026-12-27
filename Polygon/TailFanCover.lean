import Polygon.TailFanMap

/-! # Covering the marked hull by radial triangles -/
noncomputable section
namespace Polygon.Tail.Fan
open Selection Set OrbitMark Filter Topology
variable {n : ℕ} [NeZero n]

lemma in_triangle {a b x : Plane} (hd : 0 < wedge a b)
    (h₁ : 0 ≤ wedge a x) (h₂ : 0 ≤ wedge x b)
    (he : wedge a x + wedge x b ≤ wedge a b) :
    x ∈ convexHull ℝ ({0,a,b} : Set Plane) := by
  let t := wedge x b / wedge a b
  let u := wedge a x / wedge a b
  have ht : 0 ≤ t := div_nonneg h₂ hd.le
  have hu : 0 ≤ u := div_nonneg h₁ hd.le
  have htu : t + u ≤ 1 := by
    unfold t u
    rw [← add_div,div_le_iff₀ hd]
    linarith
  let c : Fin 3 → ℝ := ![1-t-u,t,u]
  let v : Fin 3 → Plane := ![0,a,b]
  have hh : ∑ i, c i • v i ∈ convexHull ℝ ({0,a,b} : Set Plane) := by
    apply (convex_convexHull ℝ _).sum_mem
    · intro i _
      fin_cases i <;> simp [c] <;> linarith
    · simp [c,Fin.sum_univ_succ]
    · intro i _
      apply subset_convexHull ℝ
      fin_cases i <;> simp [v]
  have h : ∑ i, c i • v i = x := by
    simpa [c,v,Fin.sum_univ_succ] using (cramer hd.ne' x)
  exact h ▸ hh

lemma triangle_cover (v : Fin n → Plane)
    (ha : ∀ i, 0 < wedge (v i) (v (i+1)))
    (hb : ∀ i j : Fin n, j ≠ i → j ≠ i+1 →
      wedge (v i) (v j) + wedge (v j) (v (i+1)) < wedge (v i) (v (i+1)))
    (hc : ∀ x, ∃ i, 0 ≤ wedge (v i) x ∧ 0 ≤ wedge x (v (i+1))) :
    convexHull ℝ (range v) ⊆ ⋃ i, convexHull ℝ ({0,v i,v (i+1)} : Set Plane) := by
  intro x hx
  obtain ⟨i,hi,hj⟩ := hc x
  apply mem_iUnion.mpr
  refine ⟨i,in_triangle (ha i) hi hj ?_⟩
  let s := {z | wedge (v i) z + wedge z (v (i+1)) ≤ wedge (v i) (v (i+1))}
  have hs : range v ⊆ s := by
    rintro _ ⟨j,rfl⟩
    by_cases he : j = i
    · simp [s,he,wedge,mul_comm]
    by_cases he' : j = i+1
    · simp [s,he',wedge,mul_comm]
    exact (hb i j he he').le
  have hv : Convex ℝ s := by
    intro r hr t ht a b h₁ h₂ hab
    simp only [s,mem_setOf_eq,wedge,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at *
    linear_combination a * hr + b * ht +
      (v i 0 * v (i+1) 1 - v i 1 * v (i+1) 0) * hab
  exact convexHull_min hs hv hx

def displaced (p : space n) (i : Fin n) : Plane := vertex n i + read i p

omit [NeZero n] in
lemma centered (hn : 3 ≤ n) (p : space n) : (∑ i, displaced p i) = 0 := by
  simp only [displaced,read_apply,Finset.sum_add_distrib,vertex_sum hn,p.property.1,add_zero]

lemma oriented (hn : 3 ≤ n) :
    ∀ᶠ p in 𝓝 (0 : space n), ∀ i, 0 < wedge (displaced p i) (displaced p (i+1)) := by
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun p : space n => wedge (displaced p i) (displaced p (i+1))) := by
    unfold wedge displaced
    fun_prop
  have h : 0 < wedge (displaced 0 i) (displaced 0 (i+1)) := by
    simp only [displaced,map_zero,add_zero]
    exact radial_pos hn i
  exact hc.continuousAt.eventually (lt_mem_nhds h)

end Polygon.Tail.Fan
