import Polygon.OrbitShearRecutRooms

/-! # Locating the actual hit of an inclined side -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real Billiard Transfer.Ray
variable {n : ℕ} {b : Bool} {x y s u v A B z : ℝ}

/-- Signed distance to the dividing wall varies affinely. -/
lemma crossing_fraction (hs : switch s) (hu : s*u < A) (hv : -s*v < A)
    (hz : z = v-u+s*(A+B)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      u+r*z = s*((1-r)*A+r*B) ∧ -s*((1-r)*B+r*A)+(1-r)*z = v := by
  have ha : 0 < A-s*u := sub_pos.mpr hu
  have hb : 0 < A+s*v := by linarith
  have hd := add_pos ha hb
  let r := (A-s*u)/(A-s*u+(A+s*v))
  have he : r*(A-s*u+(A+s*v)) = A-s*u := div_mul_cancel₀ _ hd.ne'
  refine ⟨r,div_pos ha hd,(div_lt_one hd).mpr (lt_add_of_pos_right _ hb),?_⟩
  rw [hz]
  rcases hs with rfl|rfl <;> constructor <;> linarith

lemma wall_times {j : ℕ} (hx : 0 < x) (hs : switch s)
    (hu : s*u < half n j b) (hv : -s*v < half n j b)
    (hz : y/x * width n j = v-u+s*(half n j b+half n j (!b))) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ F : Room, line (F.locate 0 u) (F.speed x y) (r*(width n j/x)) = F.wall n j b s r) ∧
      (∀ G : Room, line (G.wall n j (!b) (-s) r) (G.speed x y) (width n j/x - r*(width n j/x)) =
        G.locate (width n j) v) := by
  obtain ⟨r,hr,hr',he,hf⟩ := crossing_fraction hs hu hv hz
  refine ⟨r,hr,hr',?_,?_⟩
  · intro F
    rw [Room.wall,Room.travel,← he]
    congr 1 <;> field_simp
    ring
  · intro G
    rw [Room.wall,Room.travel,Bool.not_not]
    congr 1
    · field_simp
      ring
    rw [← hf]
    field_simp

variable [NeZero n] {K : Body}

theorem Tiling.bounce (T : Tiling n K) (H : Arena (0 : OrbitMark.space n) K)
    (hx : 0 < x) {j : ℕ} {F : Room} (hF : T.has j b F) (hw : 0 < width n j)
    (hl : |u| ≤ half n j b) (hr : |v| ≤ half n j b) (hs : switch s)
    (hu : s*u < half n j b) (hv : -s*v < half n j b)
    (hz : y/x * width n j = v-u+s*(half n j b+half n j (!b))) {R : Plane → Plane → Prop}
    (out : ∀ G : Room, T.has j (!b) G → R (G.locate (width n j) v) (G.speed x y)) :
    Passage n K (F.locate 0 u) (F.speed x y) (width n j/x) R := by
  obtain ⟨r,ha,hb,hin,hout⟩ := wall_times hx hs hu hv hz
  obtain ⟨G,i,hG,hvel,hwall⟩ := T.adjacent hF hs
  obtain ⟨he,hi,hs₁,hs₂⟩ := hwall r ha hb
  have ht := div_pos hw hx
  refine .inr ⟨r*(width n j/x),i,?_,?_⟩
  · unfold Run
    rw [hin]
    exact ⟨mul_pos ha ht,T.left hF hl,H.member hi,hs₁ u hl hu,hi⟩
  · have hw' := hout G
    rw [← he] at hw'
    rw [hin,hvel,Run,hw']
    refine ⟨sub_pos.mpr (mul_lt_of_lt_one_left ht hb),H.member hi,
      T.right hG (by simpa only [Bool.not_not] using hr),hs₂ v hr hv,out _ hG⟩

end Polygon.Transfer.Shear.Axis.Strips

