import Polygon.CornerRateRelativeRadius

/-! Changes of origin for planar mixed areas, and rigidity under
inclusion with the same area. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {K : Body} {X H : Set Plane} {s : ℝ}

lemma Figure.shift (h : Figure H) (v : Plane) : Figure ((fun x => x + v) '' H) := by
  refine ⟨h.compact.image (by fun_prop),?_,h.nonempty.image _⟩
  rw [show (fun x : Plane => x+v) = fun x => v+x from funext fun _ => add_comm _ _]
  exact h.convex.translate _

lemma cross_shift (X H : Set Plane) (v : Plane) :
    crossArea X ((fun x => x+v) '' H) = crossArea X H := by
  have he : X + ((fun x => x+v) '' H) = (fun y => y+v) '' (X+H) := by
    ext z
    constructor
    · intro h
      obtain ⟨x,hx,y,⟨u,hu,rfl⟩,rfl⟩ := Set.mem_add.mp h
      exact ⟨x+u,Set.add_mem_add hx hu,add_assoc _ _ _⟩
    rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,u,hu,rfl⟩ := Set.mem_add.mp hy
    exact Set.mem_add.mpr ⟨x,hx,_,mem_image_of_mem _ hu,(add_assoc _ _ _).symm⟩
  rw [crossArea,he,shift_area,shift_area,crossArea]

lemma area_rigid (h : IsCompact X) (hs : X ⊆ K.pts)
    (hvol : volume.real X = area K) : X = K.pts := by
  suffices hi : interior K.pts ⊆ X by
    apply Set.Subset.antisymm hs
    have hc := closure_minimal hi h.isClosed
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside,
      K.compact.isClosed.closure_eq] at hc
    exact hc
  intro x hx
  by_contra hn
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter h.isClosed.isOpen_compl)
    x (show x ∈ interior K.pts ∩ Xᶜ from ⟨hx,hn⟩)
  have hd : Disjoint X (ball x r) := Set.disjoint_left.mpr fun _ h₁ h₂ => (hin h₂).2 h₁
  have hu : X ∪ ball x r ⊆ K.pts :=
    Set.union_subset hs fun _ hy => interior_subset (hin hy).1
  have ha : volume.real (X ∪ ball x r) ≤ area K := measureReal_mono hu K.compact.measure_ne_top
  have hf : volume (ball x r) ≠ ⊤ :=
    ne_top_of_le_ne_top K.compact.measure_ne_top (measure_mono (Set.subset_union_right.trans hu))
  have hp : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' hf
  rw [measureReal_union hd measurableSet_ball h.measure_ne_top hf,hvol] at ha
  linarith

end Polygon.CornerRate
