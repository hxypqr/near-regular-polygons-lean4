import Polygon.OrbitShearReadWall
import Polygon.OrbitShearReadLift
import Polygon.OrbitShearReadContinuation

/-! # Complete a physical crossing of one strip by induction on collisions -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Scan
open Real OrbitMark Billiard Transfer.Ray RegularTiles
variable {n j : ℕ} [NeZero n] {a : Bool} {F : Room} {K : Body}
    {x y d u s t : ℝ} {q : Plane} {l : List (Fin n)}

omit [NeZero n] in
lemma meet (hx : 0 < x) (hd : d < 1)
    (hs : switch s) (hu : s*u < margin n j a d)
    (hv : half n j (!a) < s*(u + time n j x d*y)) :
    ∃ r : ℝ, d < r ∧ r < 1 ∧
      u+(time n j x d-time n j x r)*y = s*margin n j a r ∧
      ∀ G : Room, line (start G n j d u) (G.speed x y) (time n j x d-time n j x r) =
        G.wall n j a s r := by
  obtain ⟨r,hr,hr',he⟩ := interpolate hs hd hu hv (w := width n j/x) (y := y) rfl
  have he' : u+(time n j x d-time n j x r)*y = s*margin n j a r := by
    unfold margin time
    linarith
  refine ⟨r,hr,hr',he',?_⟩
  intro G
  rw [start,Room.travel,he',Room.wall]
  have ht : d*width n j + (time n j x d-time n j x r)*x = r*width n j := by
    rw [time,time,sub_mul,duration hx,duration hx]
    ring
  rw [ht]
  rfl

/-- The horizontal distance remaining in the cell is (1-d) times
its width. The sum of all physical flights until the right cut has
exactly the corresponding duration. -/
theorem finish_cell (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (hx : 0 < x) (hF : Has n j a F) (hd : 0 ≤ d) (hd' : d < 1)
    (hu : |u| ≤ margin n j a d)
    (ht : Trip 0 K q (start F n j d u) (F.speed x y) t l) :
    ∃ (b : Bool) (v : ℝ) (G : Room), Has n j b G ∧ |v| ≤ half n j (!b) ∧
      Lift n j a b u v (time n j x d*y) ∧
      Remainder n K q (G.locate (width n j) v) (G.speed x y) (t-time n j x d) := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, l.length < m := ⟨l.length+1,by omega⟩
  induction m generalizing l a F d u t with
  | zero => omega
  | succ m ih =>
    let v := u + time n j x d*y
    by_cases hv : |v| ≤ half n j (!a)
    · have hp : 0 < time n j x d := mul_pos (sub_pos.mpr hd') (div_pos hF.positive hx)
      have he := hF.right_mem hn H hv
      unfold v at he
      rw [← arrive F n j hx] at he
      have ha := ht.advance H hp he
      rw [arrive _ _ _ hx] at ha
      exact ⟨a,v,F,hF,hv,Lift.advance _ _ _ _ _,ha⟩
    obtain ⟨s,hs,hv'⟩ : ∃ s : ℝ, switch s ∧ half n j (!a) < s*v := by
      rcases lt_or_ge v 0 with h|h
      · exact ⟨-1,.inr rfl,by rw [neg_one_mul,← abs_of_neg h];exact lt_of_not_ge hv⟩
      · exact ⟨1,.inl rfl,by rw [one_mul,← abs_of_nonneg h];exact lt_of_not_ge hv⟩
    have hs₀ := strict_margin hn H hF hx hd' hu hs ht hv'
    obtain ⟨r,hr,hr',hz,hp⟩ := meet hx hd' hs hs₀ hv'

    obtain ⟨i,hi⟩ := hF.neighbor_wall hn hs
    obtain ⟨hg,he⟩ := hi r (hd.trans_lt hr) hr'
    rw [← hp F] at he
    have ht' : 0 < time n j x d-time n j x r :=
      sub_pos.mpr (mul_lt_mul_of_pos_right (by linarith : 1-r < 1-d) (div_pos hF.positive hx))
    obtain ⟨l',hl,hu'⟩ := ht.hit_shrinks H ht' he
    rw [hp F,hg,Room.neighbor_speed hn F (width n j) _ _ i] at hu'
    let z := -s*margin n j (!a) r
    have hG := hF.neighbor i
    have h₀ : |z| ≤ margin n j (!a) r := by
      have h₀ : 0 ≤ margin n j (!a) r := add_nonneg
        (mul_nonneg (sub_nonneg.mpr hr'.le) (half_ge_zero hn hF.1 _))
        (mul_nonneg (hd.trans hr.le) (half_ge_zero hn hF.1 _))
      unfold z
      rw [abs_mul,abs_neg,hs.abs,one_mul,abs_of_nonneg h₀]
    obtain ⟨b,w,G,hB,hw,hL,hR⟩ := ih hG (hd.trans hr.le) hr' h₀ hu' (by omega)
    refine ⟨b,w,G,hB,hw,?_,?_⟩
    · have hc : Lift n j a (!a) (s*margin n j a r) z 0 := by
        unfold z margin
        rw [Bool.not_not]
        exact changed n j a hs r
      rw [← hz] at hc
      have hh := ((Lift.advance n j a u ((time n j x d-time n j x r)*y)).join hc).join hL
      rwa [show (time n j x d-time n j x r)*y+0+time n j x r*y = time n j x d*y by ring] at hh
    · rwa [show t-(time n j x d-time n j x r)-time n j x r = t-time n j x d by ring] at hR

end Polygon.Transfer.Shear.Axis.Strips.Scan

