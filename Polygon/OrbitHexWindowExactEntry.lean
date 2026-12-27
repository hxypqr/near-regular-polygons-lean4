import Polygon.OrbitHexWaveLaunch
import Polygon.OrbitWordParamConeTaper

/-! # Both ends of every model hexagonal leg enter their open sectors
The test uses the two positive coefficients of the outgoing ray in the
basis of incident polygon sides. It is stable under placement and reversal. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Physical Transfer OrbitMark DihedralGroup
open Transfer.NormalForm.Sectors Tail.Fan Tail.Fan.OrientedHull

def OpenRay (i : Fin 6) (x : Plane) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ x = u • side i + v • back i

private lemma at_zero (a b : ℝ) (ha : a < 0) (hab : a + b < 0) :
    OpenRay 0 (lat a b) := by
  refine ⟨-a,-(a+b),by linarith,by linarith,?_⟩
  rw [side,back,show (0:Label)+1 = 1 by decide,show (0:Label)-1 = 5 by decide,
    v0,v1,v5,lat_sub,lat_sub,lat_smul,lat_smul,lat_add]
  congr 1 <;> ring

private lemma at_one (a b : ℝ) (hb : b < 0) (hab : a + b < 0) :
    OpenRay 1 (lat a b) := by
  refine ⟨-(a+b),-b,by linarith,by linarith,?_⟩
  rw [side,back,show (1:Label)+1 = 2 by decide,show (1:Label)-1 = 0 by decide,
    v0,v1,v2,lat_sub,lat_sub,lat_smul,lat_smul,lat_add]
  congr 1 <;> ring

private lemma at_two (a b : ℝ) (ha : 0 < a) (hb : b < 0) :
    OpenRay 2 (lat a b) := by
  refine ⟨-b,a,by linarith,ha,?_⟩
  rw [side,back,show (2:Label)+1 = 3 by decide,show (2:Label)-1 = 1 by decide,
    v1,v2,v3,lat_sub,lat_sub,lat_smul,lat_smul,lat_add]
  congr 1 <;> ring

def BothEnds (p : Leg 6) := OpenRay p.start (outgoing p) ∧ OpenRay p.finish (incoming p)

private lemma short01 {b : ℕ} (hb : 0 < b) : BothEnds (leg01 hb) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  change OpenRay 0 (ray 0 1 (w01 b)) ∧ OpenRay 1 (ray 1 0 (w01 b).reverse)
  rw [rayO01 hb,rayI01 hb]
  exact ⟨at_zero _ _ (by linarith) (by linarith),at_one _ _ (by linarith) (by linarith)⟩

private lemma short12 {b : ℕ} (hb : 0 < b) : BothEnds (leg12 hb) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  change OpenRay 1 (ray 1 2 (w12 b)) ∧ OpenRay 2 (ray 2 1 (w12 b).reverse)
  rw [rayO12 hb,rayI12 hb]
  exact ⟨at_one _ _ (by linarith) (by linarith),at_two _ _ (by linarith) (by linarith)⟩

lemma model_both {b : ℕ} (hb : 0 < b) (o : Bool) (i : Fin 3) : BothEnds (legs hb o i) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
  · exact short01 (by decide : 0 < 17)
  · exact short12 (by decide : 0 < 24)
  change OpenRay 2 (ray 2 0 (w20 b o)) ∧ OpenRay 0 (ray 0 2 (w20 b o).reverse)
  cases o
  · rw [rayOalt hb,rayIalt hb]
    exact ⟨at_two _ _ (by linarith) (by linarith),at_zero _ _ (by linarith) (by linarith)⟩
  rw [rayO20 hb,rayI20 hb]
  exact ⟨at_two _ _ (by linarith) (by linarith),at_zero _ _ (by linarith) (by linarith)⟩

lemma OpenRay.move {i : Fin 6} {x : Plane} (h : OpenRay i x) (g : Physical.Group) :
    OpenRay (perm g i) (ortho g x) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  cases g with
  | r m =>
    have ht : perm (r m) i - 1 = perm (r m) (i-1) := by
      change posIdx m + i - 1 = posIdx m + (i-1)
      abel
    refine ⟨u,v,hu,hv,?_⟩
    simp only [side,back,next_r,ht,map_add,map_smul,map_sub,ortho_vertex]
  | sr m =>
    have ht := next_sr m (i-1)
    rw [sub_add_cancel] at ht
    have ht' := eq_sub_of_add_eq (next_sr m i)
    refine ⟨v,u,hv,hu,?_⟩
    simp only [side,back,ht,←ht',map_add,map_smul,map_sub,ortho_vertex]
    rw [add_comm]

lemma BothEnds.place {p : Leg 6} (h : BothEnds p) (g : Physical.Group) :
    BothEnds (Physical.place g p) := by
  rw [BothEnds,place_out,place_in]
  exact ⟨h.1.move g,h.2.move g⟩

lemma BothEnds.reverse {p : Leg 6} (h : BothEnds p) : BothEnds (rev p) := by
  rw [BothEnds,rev_out,rev_in]
  exact ⟨h.2,h.1⟩

theorem family_both {b : ℕ} (hb : 0 < b) (k : Fin 48) (i : Fin 3) :
    BothEnds (((family hb).circuits k).legs i) := by
  change BothEnds ((Physical.oriented hb (order48 k).1 (order48 k).2).legs i)
  unfold Physical.oriented
  dsimp only
  split
  · exact ((model_both hb _ (-i-1)).place _).reverse
  exact (model_both hb _ i).place _

lemma OpenRay.negative {i j : Fin 6} {x : Plane} (h : OpenRay i x)
    (hj : j = i-1 ∨ j = i-1+1) : line (displaced (0:space 6)) j x < 0 := by
  have H := (oriented_hulls (by decide : 3 ≤ 6)).self_of_nhds
  have hp (a : Fin 6) : vertex 6 a = displaced (0:space 6) a := (point_zero a).symm
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  rw [side,back,hp,hp,hp,map_add,map_smul,map_smul,map_sub,map_sub,smul_eq_mul,smul_eq_mul]
  have hc : ∀ a : Fin 6, a+1 ≠ a-1 ∧ a+1 ≠ a ∧ a-1 ≠ a := by decide
  rcases hj with rfl|rfl
  · have he := (H.ends (i-1)).2
    rw [sub_add_cancel] at he
    have hf := H.off (i-1) (i+1) (hc i).1 (by rw [sub_add_cancel];exact (hc i).2.1)
    rw [he,(H.ends _).1,sub_self,mul_zero,add_zero]
    exact mul_neg_of_pos_of_neg hu (sub_neg.mpr hf)
  rw [sub_add_cancel,(H.ends i).1,(H.ends i).2,sub_self,mul_zero,zero_add]
  exact mul_neg_of_pos_of_neg hv (sub_neg.mpr (H.off _ _ (hc i).2.2 (hc i).1.symm))

theorem family_inward {b : ℕ} (hb : 0 < b) (k : Fin 48) :
    inward ((family hb).circuits k) := by
  intro i j hj
  have hi := (family_both hb k (i-1)).2
  rw [((family hb).circuits k).joins i] at hi
  exact ⟨hi.negative hj,(family_both hb k i).1.negative hj⟩

end Polygon.Hexagon.Packet
