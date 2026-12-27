import Polygon.OrbitRouteTransport

/-! # Reflection parity and full marked developments of nongliding legs

If the same outgoing ray also gives a genuine open billiard leg, no
initial gliding cancellation is possible. Only pairs of consecutive
equal reflection letters can be removed, so the isometry on every
mark and the Dirichlet sign are preserved. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i j : Fin n}
    {p q v : Plane} {w : List (Fin n)} {s t : ℝ}

lemma Trip.starts_inward (H : Arena z K) (h : Trip z K q p v t w)
    (hi : face z i p = 1) : face z i v < 0 := by
  obtain ⟨s,hs⟩ : ∃ s, Flight K p v s := by
    cases h with
    | stop hf _ _ => exact ⟨_,hf⟩
    | step hf _ _ => exact ⟨_,hf⟩
  have hx := (H.strict _).mp (hs.inside _ ⟨half_pos hs.pos,half_lt_self hs.pos⟩) i
  rw [line,map_add,map_smul,smul_eq_mul,hi] at hx
  by_contra! hv
  linarith [mul_nonneg (half_pos hs.pos).le hv]

namespace Contacts

theorem reduce_signed (h : Contacts z p q w t) :
    ∃ l, Contacts z p q l t ∧ Separate l ∧ (-1:ℝ)^l.length = (-1:ℝ)^w.length ∧
      ∀ (u : space n) y, Path.iso u l y = Path.iso u w y := by
  induction h with
  | straight hs => exact ⟨[],.straight hs,trivial,rfl,fun _ _ => rfl⟩
  | @hit p a q i w s t ha hs h ih =>
    obtain ⟨l,hl,hsep,hlen,he⟩ := ih
    by_cases hh : Separate (i::l)
    · refine ⟨i::l,.hit ha hs hl,hh,by rw [List.length_cons,List.length_cons,pow_succ,pow_succ,hlen],fun u y => ?_⟩
      change reflectSide i u (Path.iso u l y) = reflectSide i u (Path.iso u w y)
      rw [he]
    cases l with
    | nil => exact (hh trivial).elim
    | cons j l =>
      have hij : i = j := by by_contra he;exact hh ⟨he,hsep⟩
      subst j
      cases hl with
      | @hit _ b _ _ _ r u hb hr h' =>
        refine ⟨l,(h'.prepend hr).prepend hs,hsep.tail,?_,fun u y => ?_⟩
        · rw [List.length_cons,pow_succ,←hlen,List.length_cons,pow_succ];ring
        · change _ = reflectSide i u (Path.iso u w y)
          rw [←he]
          exact (bounce_twice _ _ _).symm



theorem signed (H : Arena (0:space n) K) {M : Leg n} (hm : Trajectory K M 0)
    (hc : Contacts 0 (point M.start 0) (point M.finish 0) w t)
    (he : dist (point M.start 0) (Path.iso 0 w (point M.finish 0)) = t)
    (hv : Path.iso 0 w (point M.finish 0) - point M.start 0 = outgoing M) :
    (-1:ℝ)^M.word.length = (-1:ℝ)^w.length ∧
    ∀ (u : space n) p, Path.iso u M.word p = Path.iso u w p := by
  obtain ⟨l,h,hsep,hs,hh⟩ := hc.reduce_signed
  have hv' : Path.iso 0 l (point M.finish 0) - point M.start 0 = velocity M 0 := by
    rw [hh]
    exact hv
  have hi (i : Fin n) (hi : face 0 i (point M.start 0) = 1) :
      face 0 i (Path.iso 0 l (point M.finish 0)) < 1 := by
    have hu := Trip.starts_inward H hm hi
    rw [←hv',map_sub,hi] at hu
    linarith
  have he' : dist (point M.start 0) (Path.iso 0 l (point M.finish 0)) = t := by rw [hh,he]
  have hp (i) (v) (hiv : l = i::v) : face 0 i (point M.start 0) < 1 := by
    subst l
    refine ((H.bound i M.start).eq_or_lt).resolve_left fun hf => ?_
    cases h with
    | @hit _ a _ _ _ r u ha hr hh =>
      have had := H.hit_eq ha
      obtain ⟨α,β,hα,hβ,h₁,h₂⟩ := (tight ha hr hh he').2.2
      rw [←h₂,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hf] at had
      have hh' := hi i hf
      have hz : 0 < β := hβ.lt_of_ne fun h₀ => by
        rw [←h₀,add_zero] at h₁
        rw [←h₀,h₁,zero_smul,one_smul,add_zero] at h₂
        exact disjoint_left.mp (H.no_vertex i) ha (h₂ ▸ H.vertex _)
      linarith [mul_lt_mul_of_pos_left hh' hz]
  have hg := h.pass H (H.vertex _) hsep hp he'
    (v:=Path.iso 0 l (point M.finish 0)-point M.start 0) (by simp [line]) one_pos
  have hn : unfolded M.finish l 0 ≠ point M.start 0 := by
    apply sub_ne_zero.mp
    rw [moved_endpoint,← Path.iso_move,hv']
    exact sub_ne_zero.mpr M.nonzero
  let L : Leg n := ⟨M.start,M.finish,l,hn⟩
  have hu : velocity L 0 = velocity M 0 := by
    rw [velocity,moved_endpoint,←Path.iso_move]
    exact hv'
  have ha : Accepts L 0 := by
    refine ⟨?_,fun hl i => ?_⟩
    · rw [hu,←hv']
      exact hg
    change l = [] at hl
    rcases (H.bound i M.start).eq_or_lt with h'|h'
    · have hf := hi i h'
      rw [hl] at hf
      exact .inr hf
    exact .inl h'
  have hw : M.word = l := congrArg Leg.word (unique H ((test H M).mp hm) ha rfl hu.symm)
  rw [hw]
  exact ⟨hs,hh⟩

end Contacts
end Polygon.Transfer.Shear.Billiard
