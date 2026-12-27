import Polygon.OrbitCylinderWrapFold
import Polygon.OrbitShearCoreLoop

/-! # Labelled edges of a strip and their changes of frame -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray Core
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F G : Room}
    {s u v x y : ℝ} {i k l : Fin n} {p q : Plane}

def Bounds (i : Fin n) (p q : Plane) : Prop :=
  (p = vertex n i ∧ q = vertex n (i+1)) ∨ (p = vertex n (i+1) ∧ q = vertex n i)

def Panel (j : ℕ) (a : Bool) (F : Room) (s : ℝ) (i : Fin n) : Prop :=
  Bounds i (F.locate 0 (s*half n j a)) (F.locate (width n j) (s*half n j (!a)))

lemma Bounds.exchange (h : Bounds i p q) : Core.flip i p = q ∧ Core.flip i q = p := by
  have h₀ : Core.flip i (vertex n i) = vertex n (i+1) := by rw [flip_vertex];congr 1;abel
  have h₁ : Core.flip i (vertex n (i+1)) = vertex n i := by rw [flip_vertex];congr 1;abel
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h₀,h₁⟩
  · exact ⟨h₁,h₀⟩

lemma Bounds.edge (h : Bounds i p q) (hr : 0 < x) (hr' : x < 1) :
    (1-x) • p + x • q ∈ Billiard.edge 0 i := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨1-x,x,by linarith,hr,by ring,by rw [point_zero,point_zero]⟩
  · exact ⟨x,1-x,hr,by linarith,by ring,by rw [point_zero,point_zero,add_comm]⟩

lemma panel_exists (hn : 5 ≤ n) (hF : Has n j a F) (hs : switch s) :
    ∃ i : Fin n, Panel j a F s i := hF.rim hn hs

lemma Panel.edge (h : Panel j a F s i) (hr : 0 < x) (hr' : x < 1) :
    F.wall n j a s x ∈ Billiard.edge 0 i := by
  rw [Room.wall_endpoints]
  exact Bounds.edge h hr hr'

lemma Panel.other (h : Panel j a F (-s) k) (i : Fin n) :
    Panel j (!a) (F.neighbor (width n j) i) s (i+i-k) := by
  rw [Panel,Room.neighbor_locate,Room.neighbor_locate,sub_zero,sub_self,
    Bool.not_not,← neg_mul,← neg_mul]
  have he : Core.flip i (vertex n k) = vertex n (i+i-k+1) := by
    rw [flip_vertex];congr 1;abel
  have hf : Core.flip i (vertex n (k+1)) = vertex n (i+i-k) := by
    rw [flip_vertex];congr 1;abel
  rcases h with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact .inl ⟨by rw [hq,hf],by rw [hp,he]⟩
  · exact .inr ⟨by rw [hq,he],by rw [hp,hf]⟩

end Polygon.Transfer.Shear.Axis.Strips.Wrap
