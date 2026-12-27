import Polygon.CapacityCanonicalLayout
import Polygon.FromCapacity

/-! The folding map used in the detection theorem is canonical on the
regular polygon. Its only spectral input consists of rotations to a
fixed side and reflection in that side's midpoint. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Clusters

variable {n : ℕ} {R : Body}

theorem point_cover (hn : 3 ≤ n) (hR : Regular n R) (p : Boundary R) :
    ∃ i : Fin n, ∃ x ∈ Icc (0:ℝ) 1, point hn hR i x = p := by
  obtain ⟨i,hi⟩ := touches hn hR p.property
  let z := inner ℝ (turn (Contact.normal n i)) p.val
  have he := radial_val i z
  rw [split_face hi] at he
  have hb : |z| ≤ edge := sub_nonneg.mp (he ▸ radial_nonneg hn hR p)
  rw [abs_le] at hb
  have hx : edge + z ∈ Icc (0:ℝ) 1 := by
    unfold edge at *
    constructor <;> linarith
  refine ⟨i,_,hx,Subtype.ext ?_⟩
  dsimp only [point]
  rw [offset_eq hx,add_sub_cancel_left]
  exact split_face hi

def zeroSide {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨0,by omega⟩

/-- Isometric action on one whole eigenspace, expressed by its
boundary quotients at two points. -/
def Match (g : ℕ → Boundary R → ℝ) (p q : Boundary R) : Prop :=
  ∀ (Λ : Set.range (eigen R)) (I : Finset ℕ),
    (∀ j, j ∈ I ↔ eigen R j = Λ.val) →
    ∃ U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I,
      vector I g q = U (vector I g p)

structure Symmetry (hn : 3 ≤ n) (hR : Regular n R) (g : ℕ → Boundary R → ℝ) : Prop where
  rotate : ∀ i, ∀ x ∈ Icc (0:ℝ) 1,
    Match g (point hn hR i x) (point hn hR (zeroSide hn) x)
  reflect : ∀ x ∈ Icc (0:ℝ) 1,
    Match g (point hn hR (zeroSide hn) x) (point hn hR (zeroSide hn) (1-x))

def folding (hn : 3 ≤ n) (hR : Regular n R) {g : ℕ → Boundary R → ℝ}
    (h : Symmetry hn hR g) : Folding R g (fun p => radial n p.val) where
  γ := point hn hR (zeroSide hn)
  range := by
    intro p
    exact ⟨radial_nonneg hn hR p,sub_le_self _ (Real.sqrt_nonneg _)⟩
  cont := (point_cont hn hR _).continuousOn
  right := by
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans (by norm_num)⟩
    rw [point_fold hn hR _ x hx',fold,min_eq_left (by linarith [hx.2])]
  symmetry := by
    intro p Λ I hI
    obtain ⟨i,x,hx,rfl⟩ := point_cover hn hR p
    obtain ⟨U,hU⟩ := h.rotate i x hx Λ I hI
    rw [point_fold hn hR i x hx,fold]
    rcases le_total x (1-x) with hx'|hx'
    · rw [min_eq_left hx']
      exact ⟨U,hU⟩
    obtain ⟨V,hV⟩ := h.reflect x hx Λ I hI
    rw [min_eq_right hx',hV,hU]
    exact ⟨U.trans V,rfl⟩

end Polygon.Capacity.Side
