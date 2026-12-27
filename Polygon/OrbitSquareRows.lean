import Polygon.OrbitSquareFrames
import Polygon.OrbitSquareProject

/-! # From the five local matrices to the seven independent rows -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Physical
open OrbitMark Square Square.Domain Filter Topology Transfer Low CornerRate
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {R : Body} {m n : ℕ} {ι : Type} [Fintype ι] {hR : Regular 4 R}
    {hs : Selected m n}

def FromSplitting (hR : Regular 4 R) (A : Invariants 4 ι) (r : Square.Row) :=
  ∃ (i : ℕ) (c : ℝ), Doublet R i ∧
    paperEquiv A r = c • A.presentationMap.project (Wave.jet 4 (splitting (by decide) hR i))

lemma EvenFrame.row (h : EvenFrame hR hs) (A : Invariants 4 ι) :
    FromSplitting hR A (evenRow (splittingL m n / stretch m n)) := by
  obtain ⟨f,g,a,hf,hg,ha,ef,eg,ea,he⟩ := h
  obtain ⟨p,hp⟩ := hf.row A
  obtain ⟨q,hq⟩ := hg.row A
  obtain ⟨t,ht⟩ := ha.row A
  obtain ⟨hm,hn,_⟩ := hs.positive
  have hmn : m < n := by unfold Selected at hs; omega
  rw [ef, variationB, stretch_integral hR hm hn] at hp
  rw [eg, variationL, half_difference hR hm hn] at hq
  rw [ea] at ht
  refine ⟨start hR hs, (stretch m n ^ 2)⁻¹, start_doublet hR hs, ?_⟩
  rw [project_split hR A (start_doublet hR hs)]
  exact (coordinates A).even_split (H:=splitting (by decide) hR (start hR hs)) (stretch_ne hmn)
      hp hq ht he

lemma OddFrame.row (h : OddFrame hR hs) (ho : Odd (m+n)) (A : Invariants 4 ι) :
    ∃ w, FromSplitting hR A (oddRow (Kmixed m n / Square.off m n) w) := by
  obtain ⟨f,g,a,t,hf,hg,ha,ht,ea,et,he⟩ := h
  obtain ⟨p,hp⟩ := hf.row A
  obtain ⟨q,hq⟩ := hg.row A
  obtain ⟨r,hr⟩ := ha.row A
  obtain ⟨u,hu⟩ := ht.row A
  obtain ⟨hm,hn,_⟩ := hs.positive
  have hmn : m < n := by unfold Selected at hs; omega
  rw [ea, variationD, D₀ hR ho] at hr
  rw [et, coupling_eq hR hm hn ho] at hu
  obtain ⟨w,hw⟩ := (coordinates A).odd_split
    (H:=splitting (by decide) hR (start hR hs)) (off_ne hm hmn) hp hq hr hu he
  refine ⟨w,start hR hs,(Square.off m n ^ 2)⁻¹,start_doublet hR hs,?_⟩
  rw [project_split hR A (start_doublet hR hs)]
  exact hw

theorem Frames.rows (h : Frames hR) (hn : 3 ≤ 4) (A : Invariants 4 ι) :
    SquareRows realLaw hn hR A (11/20) (Tail.arcBound hn hR) := by
  obtain ⟨S,l,p,hS,hs,ha,hp⟩ := geometry hn hR A
  have h13 := (h.even (m:=1) (n:=3) (by unfold Selected; omega) ⟨2,rfl⟩).row A
  have h24 := (h.even (m:=2) (n:=4) (by unfold Selected; omega) ⟨3,rfl⟩).row A
  have h15 := (h.even (m:=1) (n:=5) (by unfold Selected; omega) ⟨3,rfl⟩).row A
  obtain ⟨w,h12⟩ := (h.odd (m:=1) (n:=2) (by unfold Selected; omega)
    ⟨1,rfl⟩).row ⟨1,rfl⟩ A
  obtain ⟨w',h14⟩ := (h.odd (m:=1) (n:=4) (by unfold Selected; omega)
    ⟨2,rfl⟩).row ⟨2,rfl⟩ A
  refine ⟨S,paperEquiv A,l,p,w,w',1,1,hS,hs,by rw [one_smul,ha],by rw [one_smul,hp],?_⟩
  intro r hr
  simp only [splitRows, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact h13
  · exact h24
  · exact h15
  · exact h12
  · exact h14

end Polygon.OrbitFactor.Quad.Physical
