import Polygon.OrbitMarkSpace
import Polygon.OrbitMarkDihedral
import Polygon.OrbitVertices

/-! # Concrete orthogonal representation and vertex marking

The full dihedral action permutes the labels and acts by the same plane
symmetry on each displacement. It preserves the centroid and the zero
rotation condition, and its order is exactly twice the number of vertices.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
open Finset Set Filter Topology Metric

variable {n : ℕ} [NeZero n]

def rearrange (g : DihedralGroup n) (x : space n) : Lists n :=
  WithLp.toLp 2 (fun i => ortho g (x.val ((perm g).symm i)))

theorem rearrange_apply (g : DihedralGroup n) (x : space n) (i : Fin n) :
    rearrange g x (perm g i) = ortho g (x.val i) := by
  simp only [rearrange,PiLp.toLp_apply,Equiv.symm_apply_apply]

theorem rearrange_mem (g : DihedralGroup n) (x : space n) : rearrange g x ∈ space n := by
  constructor
  · rw [← Equiv.sum_comp (perm g)]
    simp only [rearrange_apply,← map_sum,x.property.1,map_zero]
  · change (∑ i, inner ℝ (J (vertex n i)) (rearrange g x i)) = 0
    rw [← Equiv.sum_comp (perm g)]
    simp only [rearrange_apply,← ortho_vertex]
    rcases ortho_J g with h|h
    · simp only [← h,LinearIsometryEquiv.inner_map_map]
      exact x.property.2
    · have h' (v : Plane) : J (ortho g v) = -ortho g (J v) := by rw [h,neg_neg]
      simp only [h',inner_neg_left,LinearIsometryEquiv.inner_map_map,sum_neg_distrib]
      exact neg_eq_zero.mpr x.property.2

def act (g : DihedralGroup n) : space n →ₗ[ℝ] space n where
  toFun x := ⟨rearrange g x,rearrange_mem g x⟩
  map_add' x y := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change rearrange g (x+y) i = rearrange g x i + rearrange g y i
    simp only [rearrange,PiLp.toLp_apply,Submodule.coe_add,PiLp.add_apply,map_add]
  map_smul' r x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change rearrange g (r • x) i = r • rearrange g x i
    simp only [rearrange,PiLp.toLp_apply,Submodule.coe_smul_of_tower,PiLp.smul_apply,map_smul]

theorem act_apply (g : DihedralGroup n) (x : space n) (i : Fin n) :
    (act g x).val (perm g i) = ortho g (x.val i) := rearrange_apply g x i

def action (n : ℕ) [NeZero n] : DihedralGroup n →* (space n →ₗ[ℝ] space n) where
  toFun := act
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (act 1 x).val i = x.val i
    simpa only [perm_one,ortho_one] using act_apply 1 x i
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply PiLp.ext
    intro i
    obtain ⟨j,rfl⟩ := (perm (g*h)).surjective i
    change (act (g*h) x).val (perm (g*h) j) = (act g (act h x)).val (perm (g*h) j)
    rw [act_apply,perm_mul,act_apply,act_apply,ortho_mul]

theorem orthogonal (n : ℕ) [NeZero n] : OrbitMetric.Orthogonal (action n) := by
  intro g x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(act g x).val‖^2 = ‖x.val‖^2
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← Equiv.sum_comp (perm g)]
  simp only [act_apply,LinearIsometryEquiv.norm_map]

theorem symmetry (g : DihedralGroup n) (i : Fin n) (x : space n) :
    ortho g (vertex n i + read i x) =
      vertex n (perm g i) + read (perm g i) (action n g x) := by
  rw [map_add,ortho_vertex,read_apply,read_apply]
  exact congrArg (vertex n (perm g i) + ·) (act_apply g x i).symm

variable {R : Body}

/-- Concrete input to the orbit and finite-spectrum results. -/
def marking (hn : 3 ≤ n) (hR : Regular n R) : Orbit.Marking (G := DihedralGroup n) (V := ↥(space n)) n R (action n) where
  r := (realize hn hR).choose
  pos := (realize hn hR).choose_spec.1
  mark := mark hn R
  L := read
  realize P hP hp := ⟨motion n P R,((realize hn hR).choose_spec.2 P hP hp).2.2⟩
  symmetry g := ⟨perm g,ortho g,symmetry g⟩

theorem marking_center (hn : 3 ≤ n) (hR : Regular n R)
    {K : ℕ → Body} (hK : ∀ j, NGon n (K j)) (ht : Approaches K R) :
    Tendsto (fun j => (marking hn hR).mark (K j)) atTop (𝓝 0) :=
  mark_limit hn hR hK ht

/-- The upper half of metric comparability has constant one in the
Euclidean displacement metric. -/
theorem gap_bound (hn : 3 ≤ n) (hR : Regular n R)
    {P Q : Body} (hP : NGon n P) (hQ : NGon n Q)
    (hp : gap P R < (marking hn hR).r) (hq : gap Q R < (marking hn hR).r)
    (g : DihedralGroup n) :
    gap P Q ≤ ‖mark hn R Q - action n g (mark hn R P)‖ := by
  let A := marking hn hR
  obtain ⟨e,he⟩ := A.realize P hP hp
  obtain ⟨f,hf⟩ := A.realize Q hQ hq
  obtain ⟨u,hu⟩ := A.hull_action g (A.mark P)
  apply (gap_le P Q ((e.trans u).trans f.symm)).trans
  rw [← hausdorffDist_image f.isometry]
  have h : f '' (((e.trans u).trans f.symm) '' P.pts) = u '' (e '' P.pts) := by
    simp [Set.image_image]
  rw [h,he,hf,hausdorffDist_comm]
  change hausdorffDist (A.hull (A.mark Q)) (u '' A.hull (A.mark P)) ≤ _
  rw [hu]
  apply hull_bound _ _ (norm_nonneg _)
  intro i
  rw [Orbit.Marking.vertices,Orbit.Marking.vertices,dist_add_left,dist_eq_norm,← map_sub]
  exact read_bound _ _

end OrbitMark
end Polygon
