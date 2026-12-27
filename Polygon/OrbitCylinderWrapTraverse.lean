import Polygon.OrbitCylinderWrapEntry

/-! # Folding a prescribed finite number of transverse wall crossings -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F : Room}
    {s r t u v x y : ℝ} {R : Plane → Plane → Prop}

lemma last (hn : 5 ≤ n) (H : Arena (0 : space n) K) (hs : switch s) (hx : 0 < x)
    (hF : Has n j a F) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hv : |v| ≤ half n j (!a)) (hv' : -s*v < half n j (!a))
    (he : -s*halfWay n j a r + (1-r)*(y/x*width n j) = v)
    (out : R (F.locate (width n j) v) (F.speed x y)) :
    Bounces n K R (F.wall n j a (-s) r) (F.speed x y) ((1-r)*(width n j/x)) := by
  have h₀ : Entry n j a s r (-s*halfWay n j a r) := .inr ⟨hr,rfl⟩
  have ht := travel F hx he
  rw [one_mul] at ht
  apply Bounces.last
  change Run n K (F.locate (r*width n j) (-s*halfWay n j a r)) _ _ _
  rw [Run,ht]
  refine ⟨mul_pos (sub_pos.mpr hr.2) (div_pos hF.positive hx),h₀.mem hn H hs hF,
    hF.right_mem hn H hv,?_,out⟩
  intro i
  by_cases h : face 0 i (F.wall n j a (-s) r) < 1
  · exact .inl h
  · exact .inr ((hF.wall_test hn H hs.opposite hr.1 hr.2 (le_of_not_gt h)).2 _ hv hv')

theorem traverse (hn : 5 ≤ n) (H : Arena (0 : space n) K) (hs : switch s) (hx : 0 < x)
    (hF : Has n j a F) (h : Entry n j a s r u) (h₀ : m = 0 → r ≠ 0)
    (hb : turns a m = b) (hv : |v| ≤ half n j (!b)) (hv' : -s*v < half n j (!b))
    (he : (1-r)*(y/x*width n j) = v-u+s*m*pitch n j)
    (out : ∀ G, Has n j b G → R (G.locate (width n j) v) (G.speed x y)) :
    Bounces n K R (F.locate (r*width n j) u) (F.speed x y) ((1-r)*(width n j/x)) := by
  induction m generalizing a F r u with
  | zero =>
    rw [turns] at hb
    subst b
    rcases h with ⟨hr,_⟩|⟨hr,rfl⟩
    · exact False.elim (h₀ rfl hr)
    · simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at he
      exact last hn H hs hx hF hr hv hv' (by rw [he,add_sub_cancel]) (out F hF)
  | succ m ih =>
    rw [turns] at hb
    rw [Nat.cast_succ] at he
    obtain ⟨t,ht,ha,hz⟩ := cross hn hF.1 hF.positive h.range.2 hs hb
      (h.strict hn hs hF.1 hF.positive) hv' he
    have ht' : t ∈ Set.Ioo (0:ℝ) 1 := ⟨h.range.1.trans_lt ht.1,ht.2⟩
    obtain ⟨G,i,hG,hvel,hwall⟩ := hF.adjacent hn H hs
    obtain ⟨hw,hi,_⟩ := hwall t ht'.1 ht'.2
    have hm : line (F.locate (r*width n j) u) (F.speed x y) ((t-r)*(width n j/x)) =
        F.wall n j a s t := travel F hx ha
    refine .next (i:=i) (r:=(t-r)*(width n j/x)) ?_ ?_
    · rw [Run,hm]
      exact ⟨mul_pos (sub_pos.mpr ht.1) (div_pos hF.positive hx),
        h.mem hn H hs hF,H.member hi,h.free hn H hs hF ht',hi⟩
    · rw [hm,hw,hvel,← sub_mul,show 1-r-(t-r) = 1-t by ring]
      exact ih hG (.inr ⟨ht',rfl⟩) (fun _ => ht'.1.ne') hb hz

end Polygon.Transfer.Shear.Axis.Strips.Wrap

