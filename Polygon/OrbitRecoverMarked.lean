import Polygon.OrbitRouteExact

/-! # Retaining one marked contact under reduction of the spelling -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Contacts
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i j : Fin n}
    {p q v x : Plane} {u w : List (Fin n)} {s t : ℝ}


lemma on_chord {a b : Plane} (ha : a ∈ edge z i) (hb : b ∈ edge z i)
    (h : dist a x + dist x b = dist a b) : reflectSide i z x = x := by
  have hx : x ∈ segment ℝ a b := mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp h)
  obtain ⟨α,β,_,_,hs,rfl⟩ := hx
  have hh : reflect z i (b-a) = b-a := by
    have h₀ := reflect_line i z a (b-a) 1
    rw [line,one_smul,add_sub_cancel,reflect_fixed hb,line,reflect_fixed ha,one_smul] at h₀
    exact (eq_sub_iff_add_eq'.mpr h₀.symm)
  rw [show α • a + β • b = line a (b-a) β by rw [show α = 1-β by linarith,line]; module,
    reflect_line,reflect_fixed ha,hh]

set_option maxHeartbeats 900000
theorem split_reduce (hu : Contacts z p x u s) (hw : Contacts z x q w t)
    (he : dist p (Path.iso z (u++w) q) = s+t) :
    ∃ u' w', Contacts z p x u' s ∧ Contacts z x q w' t ∧ Separate (u'++w') ∧
      (∀ y, Path.iso z (u'++w') y = Path.iso z (u++w) y) ∧
      Path.iso z u' x = Path.iso z u x := by
  induction hu with
  | straight hs =>
    obtain ⟨l,hl,hsep,_,h⟩ := hw.reduce
    exact ⟨[],l,.straight hs,hl,hsep,h,rfl⟩
  | @hit p a x i u r s ha hr hu ih =>
    rw [List.cons_append,add_assoc] at he
    have hs := (tight ha hr (hu.append hw) he).1
    obtain ⟨l,m,hl,hm,hsep,h,hx⟩ := ih hw hs
    by_cases h' : Separate (i::(l++m))
    · refine ⟨i::l,m,.hit ha hr hl,hm,h',fun y => ?_,?_⟩
      · exact congrArg (reflectSide i z) (h y)
      · exact congrArg (reflectSide i z) hx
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
          have h₂ := on_chord ha hb (show dist a x + dist x b = dist a b by
            linarith [hl.direct_bound,dist_triangle a x b])
          refine ⟨[],m,hl.prepend hr,hm.prepend ht,Separate.tail hsep,fun y => ?_,?_⟩
          · change _ = reflectSide i z (Path.iso z (u++w) y)
            rw [←h]
            exact (bounce_twice _ _ _).symm
          · change x = reflectSide i z (Path.iso z u x)
            rw [←hx]
            exact h₂.symm
    | cons j l =>
      have hij : i = j := by by_contra h₀;exact h' ⟨h₀,hsep⟩
      subst j
      cases hl with
      | @hit _ b _ _ _ t₀ t₁ hb ht hl =>
        refine ⟨l,m,(hl.prepend ht).prepend hr,hm,Separate.tail hsep,fun y => ?_,?_⟩
        · change _ = reflectSide i z (Path.iso z (u++w) y)
          rw [←h]
          exact (bounce_twice _ _ _).symm
        · change _ = reflectSide i z (Path.iso z u x)
          rw [←hx]
          exact (bounce_twice _ _ _).symm

end Polygon.Transfer.Shear.Billiard.Contacts
