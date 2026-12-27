import Polygon.OrbitRouteExact

/-! # Identifying the reduced contact word with the recorded leg -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Contacts
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i j : Fin n}
    {p q v x : Plane} {u w : List (Fin n)} {s t : ℝ}

theorem physical_word (H : Arena (0:space n) K) {M : Leg n} (hm : Trajectory K M 0)
    (hc : Contacts 0 (point M.start 0) (point M.finish 0) w t)
    (hsep : Separate w)
    (he : dist (point M.start 0) (Path.iso 0 w (point M.finish 0)) = t)
    (hv : Path.iso 0 w (point M.finish 0) - point M.start 0 = outgoing M) :
    M.word = w := by
  have hv' : Path.iso 0 w (point M.finish 0) - point M.start 0 = velocity M 0 := by
    exact hv
  have hi (i : Fin n) (hi : face 0 i (point M.start 0) = 1) :
      face 0 i (Path.iso 0 w (point M.finish 0)) < 1 := by
    have hu := Trip.starts_inward H hm hi
    rw [←hv',map_sub,hi] at hu
    linarith
  have he' : dist (point M.start 0) (Path.iso 0 w (point M.finish 0)) = t := he
  have hp (i) (v) (hiv : w = i::v) : face 0 i (point M.start 0) < 1 := by
    subst w
    refine ((H.bound i M.start).eq_or_lt).resolve_left fun hf => ?_
    cases hc with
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
  have hg := hc.pass H (H.vertex _) hsep hp he'
    (v:=Path.iso 0 w (point M.finish 0)-point M.start 0) (by simp [line]) one_pos
  have hn : unfolded M.finish w 0 ≠ point M.start 0 := by
    apply sub_ne_zero.mp
    rw [moved_endpoint,← Path.iso_move,hv']
    exact sub_ne_zero.mpr M.nonzero
  let L : Leg n := ⟨M.start,M.finish,w,hn⟩
  have hu : velocity L 0 = velocity M 0 := by
    rw [velocity,moved_endpoint,←Path.iso_move]
    exact hv'
  have ha : Accepts L 0 := by
    refine ⟨?_,fun hl i => ?_⟩
    · rw [hu,←hv']
      exact hg
    change w = [] at hl
    rcases (H.bound i M.start).eq_or_lt with h'|h'
    · have hf := hi i h'
      rw [hl] at hf
      exact .inr hf
    exact .inl h'
  exact congrArg Leg.word (unique H ((test H M).mp hm) ha rfl hu.symm)

end Polygon.Transfer.Shear.Billiard.Contacts
