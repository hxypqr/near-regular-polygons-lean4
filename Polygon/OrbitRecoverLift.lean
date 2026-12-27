import Polygon.OrbitRecoverMarked

/-! # Retaining one marked contact under reduction of the spelling -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Contacts
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i j : Fin n}
    {p q v x : Plane} {u w : List (Fin n)} {s t : ℝ}


set_option maxHeartbeats 900000
theorem split_lift (hu : Contacts z p x u s) (hw : Contacts z x q w t)
    (he : dist p (Path.iso z (u++w) q) = s+t)
    {Q : Plane → Prop} {y : Plane} (hy : Q y)
    (hq : ∀ i, x ∈ edge z i → ∀ y, Q y → Q (reflectSide i z y)) :
    ∃ u' w', Contacts z p x u' s ∧ Contacts z x q w' t ∧ Separate (u'++w') ∧
      (∀ y, Path.iso z (u'++w') y = Path.iso z (u++w) y) ∧
      Path.iso z u' x = Path.iso z u x ∧ ∃ y', Q y' ∧ Path.iso z u' y' = Path.iso z u y := by
  induction hu with
  | straight hs =>
    obtain ⟨l,hl,hsep,_,h⟩ := hw.reduce
    exact ⟨[],l,.straight hs,hl,hsep,h,rfl,y,hy,rfl⟩
  | @hit p a x i u r s ha hr hu ih =>
    rw [List.cons_append,add_assoc] at he
    have hs := (tight ha hr (hu.append hw) he).1
    obtain ⟨l,m,hl,hm,hsep,h,hx,y',hy',he'⟩ := ih hw hs hq
    by_cases h' : Separate (i::(l++m))
    · refine ⟨i::l,m,.hit ha hr hl,hm,h',fun y => ?_,?_,y',hy',?_⟩
      · exact congrArg (reflectSide i z) (h y)
      · exact congrArg (reflectSide i z) hx
      · exact congrArg (reflectSide i z) he'
    cases l with
    | nil =>
      cases m with
      | nil => exact (h' trivial).elim
      | cons j m =>
        have hij : i = j := by by_contra h₀;exact h' ⟨h₀,hsep⟩
        subst j
        cases hm with
        | @hit _ b _ _ _ t₀ t₁ hb ht hm =>
          have hg := hm.developed_bound
          have hp := dist_triangle a b (Path.iso z m q)
          rw [←h,List.nil_append,side_dist ha] at hs
          have hm' : dist a x + dist x b = dist a b := by
            linarith [hl.direct_bound,dist_triangle a x b]
          have h₂ := on_chord ha hb hm'
          have hf : x ∈ edge z i := (convex_openSegment (point i z) (point (i+1) z)).segment_subset ha hb
            (mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp hm'))
          refine ⟨[],m,hl.prepend hr,hm.prepend ht,Separate.tail hsep,fun y => ?_,?_,reflectSide i z y',hq i hf _ hy',?_⟩
          · change _ = reflectSide i z (Path.iso z (u++w) y)
            rw [←h]
            exact (bounce_twice _ _ _).symm
          · change x = reflectSide i z (Path.iso z u x)
            rw [←hx]
            exact h₂.symm
          · exact congrArg (reflectSide i z) he'
    | cons j l =>
      have hij : i = j := by by_contra h₀;exact h' ⟨h₀,hsep⟩
      subst j
      cases hl with
      | @hit _ b _ _ _ t₀ t₁ hb ht hl =>
        refine ⟨l,m,(hl.prepend ht).prepend hr,hm,Separate.tail hsep,fun y => ?_,?_,y',hy',?_⟩
        · change _ = reflectSide i z (Path.iso z (u++w) y)
          rw [←h]
          exact (bounce_twice _ _ _).symm
        · change _ = reflectSide i z (Path.iso z u x)
          rw [←hx]
          exact (bounce_twice _ _ _).symm
        · change _ = reflectSide i z (Path.iso z u y)
          rw [←he']
          exact (bounce_twice _ _ _).symm

end Polygon.Transfer.Shear.Billiard.Contacts
