import Polygon.OrbitShearRecutTiling
import Polygon.OrbitShearReadNext
import Polygon.OrbitShearReadCell

/-! # Following a physical trip through successive complete strips -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Scan
open Real OrbitMark Billiard Transfer.Ray RegularTiles
variable {n j : ℕ} [NeZero n] {a : Bool} {F : Room} {K : Body}
    {x y d u s t : ℝ} {i : Fin n} {l : List (Fin n)}

lemma read_one (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (hx : 0 < x) (hF : Has n j a F) (hu : |u| ≤ half n j a)
    (ht : Trip 0 K (point i 0) (F.locate 0 u) (F.speed x y) t l) :
    ∃ (C : Cell n) (G : Room), C.j=j ∧ C.left=a ∧ C.u=u ∧
      C.crosses x y ∧ Has n C.j C.right G ∧
      Remainder n K (point i 0) (G.locate (width n C.j) C.v) (G.speed x y)
        (t-width n C.j/x) := by
  obtain ⟨b,v,G,hG,hv,hL,hR⟩ := finish_cell hn H hx hF (le_refl (0:ℝ)) zero_lt_one
    (show |u| ≤ margin n j a 0 by simpa [margin,radius] using hu)
    (by simpa [start] using ht : Trip 0 K (point i 0) (start F n j 0 u) (F.speed x y) t l)
  let C : Cell n := ⟨j,hF.1,a,b,u,v,hu,by cases b <;> exact hv⟩
  refine ⟨C,G,rfl,rfl,rfl,?_,hG,?_⟩
  · obtain ⟨k,hk⟩ := hL
    refine ⟨k,?_⟩
    change y * width n j = x * ((v+center n j b)-(u+center n j a)+k*circumference n j)
    rw [time,sub_zero,one_mul] at hk
    field_simp at hk
    linarith
  · simpa only [C,time,sub_zero,one_mul] using hR

/-- The horizontal budget decreases by at least the minimum width
each time the ray meets an internal chord, even if it never reflects. -/
lemma read_path (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (hx : 0 < x) (hF : Has n j a F) (hu : |u| ≤ half n j a)
    (ht : Trip 0 K (point i 0) (F.locate 0 u) (F.speed x y) t l) :
    ∃ (C : Cell n) (tail : List (Cell n)), C.j=j ∧ C.left=a ∧ C.u=u ∧
      (C :: tail).IsChain Cell.follows ∧ ((C :: tail).getLast (by simp)).ends ∧
      t*x = width n C.j + (tail.map (fun B => width n B.j)).sum ∧
      ∀ B ∈ C :: tail, B.crosses x y := by
  obtain ⟨δ,hδ,hw⟩ := width_min hn
  obtain ⟨m,h₀⟩ := exists_nat_gt (t*x/δ)
  have hm := (div_lt_iff₀ hδ).mp h₀
  clear h₀
  induction m generalizing l j a u F t with
  | zero => rw [Nat.cast_zero,zero_mul] at hm;exact ((mul_pos ht.pos hx).not_ge hm.le).elim
  | succ m ih =>
    obtain ⟨C,G,hj,ha,hc,hx',hG,hR⟩ := read_one hn H hx hF hu ht
    by_cases he : C.ends
    · obtain ⟨k,hk⟩ := hG.last hn (v := C.v) (by rw [C.out_right];exact he)
      rw [hk] at hR
      have heq := (hR.at_vertex H).2
      have hh := (eq_div_iff hx.ne').mp (sub_eq_zero.mp heq)
      exact ⟨C,[],hj,ha,hc,by simp,by simpa using he,by simpa using hh,by simpa using hx'⟩
    obtain ⟨D,hd⟩ := next_cell hn C he
    obtain ⟨J,hJ,hp,hv⟩ := hG.joins hn H hd
    rw [hp] at hR
    obtain ⟨l',hl⟩ := hR.resume H (w := J.speed x y)
      (hv.imp (fun h => ⟨h.1,h.2 x y⟩) (fun ⟨k,he,hw⟩ => ⟨k,he,hw x y⟩))
    have h₁ : (t-width n C.j/x)*x < m * δ := by
      rw [sub_mul,div_mul_cancel₀ _ hx.ne']
      rw [Nat.cast_succ] at hm
      linarith [hw C.j C.valid]
    obtain ⟨E,tail,hE,hL,hU,hc',he',ht',hpt⟩ := ih hJ D.lower hl h₁
    have hf : C.follows E := by
      unfold Cell.follows Cell.start at hd ⊢
      rwa [hE,hL,hU]
    refine ⟨C,E :: tail,hj,ha,hc,List.isChain_cons_cons.mpr ⟨hf,hc'⟩,?_,?_,?_⟩
    · simpa using he'
    · rw [List.map_cons,List.sum_cons]
      rw [sub_mul,div_mul_cancel₀ _ hx.ne'] at ht'
      linarith
    · intro B hB
      rcases List.mem_cons.mp hB with rfl|h
      · exact hx'
      · exact hpt _ h

/-- The three entrance coordinates are preserved, so a later re-cut may
start in precisely the same sector. -/
theorem itinerary (hn : 5 ≤ n) (hK : Regular n K)
    (hx : 0 < x) (hF : Has n j a F) (hu : |u| = half n j a)
    (ht : Trip 0 K (point i 0) (F.locate 0 u) (F.speed x y) 1 l) :
    ∃ P : Itinerary n, P.first.j=j ∧ P.first.left=a ∧ P.first.u=u ∧ P.casts x y := by
  obtain ⟨C,t,hj,ha,hc,h₁,h₂,h₃,h₄⟩ := read_path hn (regular (by omega) hK) hx hF hu.le ht
  have hi : C.begins := by
    rw [Cell.begins,← C.in_left,hj,ha,hc]
    exact hu
  rw [one_mul] at h₃
  exact ⟨⟨C,t,h₁,hi,h₂⟩,hj,ha,hc,h₃,h₄⟩

end Polygon.Transfer.Shear.Axis.Strips.Scan

