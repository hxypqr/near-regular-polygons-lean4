import Polygon.CapacityFaces
import Polygon.CapacityLayout

/-! Explicit disjoint side charts for the regular n-gon. The canonical
folded distance depends only on distance to the center. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Tangential Clusters
open scoped RealInnerProductSpace

variable {n : ℕ} {R : Body}

def openEdge (R : Body) (i : Fin n) : Set (Boundary R) :=
  {p | ⟪Contact.normal n i,p.val⟫ = apothem n ∧ 0 < radial n p.val}

def readEdge (R : Body) (i : Fin n) (p : Boundary R) : ℝ :=
  edge + ⟪turn (Contact.normal n i),p.val⟫

def offset (x : ℝ) := max (-edge) (min edge (x-edge))

lemma offset_bound (x : ℝ) : |offset x| ≤ edge := by
  rw [offset,abs_le]
  exact ⟨le_max_left ..,max_le (by linarith [edge_pos]) (min_le_left ..)⟩

lemma offset_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : offset x = x-edge := by
  obtain ⟨hl,hr⟩ := hx
  rw [offset,min_eq_right (by unfold edge; linarith),max_eq_right (by linarith)]

def point (hn : 3 ≤ n) (hR : Regular n R) (i : Fin n) (x : ℝ) : Boundary R :=
  ⟨_,face_boundary hn hR i _ (offset_bound x)⟩

lemma point_cont (hn : 3 ≤ n) (hR : Regular n R) (i : Fin n) :
    Continuous (point hn hR i) := by
  unfold point offset
  fun_prop

lemma point_fold (hn : 3 ≤ n) (hR : Regular n R) (i : Fin n) (x : ℝ) (hx : x ∈ Icc 0 1) :
    radial n (point hn hR i x).val = fold x := by
  rw [point,radial_val,offset_eq hx,fold]
  rcases le_total x edge with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left (by unfold edge at h; linarith)]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right (by unfold edge at h; linarith)]
  unfold edge
  ring

lemma read_mem {i : Fin n} {p : Boundary R} (hp : p ∈ openEdge R i) :
    readEdge R i p ∈ Ioo (0:ℝ) 1 := by
  have hz := abs_lt.mp (tangent_lt hp.1 hp.2)
  unfold readEdge edge
  unfold edge at hz
  constructor <;> linarith

def layout (hn : 3 ≤ n) (hR : Regular n R) : Layout n (fun p : Boundary R => radial n p.val) where
  sides := openEdge R
  measurable := by
    intro i
    have hc : Continuous (fun p : Boundary R => ⟪Contact.normal n i,p.val⟫) :=
      continuous_const.inner continuous_subtype_val
    exact (isClosed_eq hc continuous_const).measurableSet.inter
      (isOpen_lt continuous_const ((radial_cont n).comp continuous_subtype_val)).measurableSet
  disjoint := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (face_unique hn hR hi.1 hj.1 hi.2)
  vertices := by
    intro p hp
    obtain ⟨i,hi⟩ := touches hn hR p.property
    exact (radial_nonneg hn hR p).eq_or_lt.resolve_right
      (fun h => hp (mem_iUnion.mpr ⟨i,hi,h⟩)) |>.symm
  γ := point hn hR
  parametrization := fun i => (point_cont hn hR i).measurable
  folds := fun i x hx => point_fold hn hR i x (Ioo_subset_Icc_self hx)
  coord := readEdge R
  reads := by
    intro i
    exact (continuous_const.add (continuous_const.inner continuous_subtype_val)).measurable
  inside := fun _ _ hp => read_mem hp
  inverse := by
    intro i p hp
    apply Subtype.ext
    have hx := Ioo_subset_Icc_self (read_mem hp)
    dsimp only [point]
    rw [offset_eq hx,readEdge,add_sub_cancel_left]
    exact split_face hp.1

end Polygon.Capacity.Side
