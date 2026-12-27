import Polygon.OrbitShearSectorLeg
import Polygon.OrbitShearSectorReflect

/-! # The angular lift remains correct through two immediate wall changes -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real OrbitMark Billiard RegularTiles
variable {n j : ℕ} [NeZero n] {K : Body} {i k : Fin n} {a : Bool}
    {F G : Room} {t u l x z : ℝ} {M : Leg n}

def Window (i : Fin n) (F : Room) (u : ℝ) :=
  Forward i F.X u ∧ ∃ c ∈ Set.Icc (0:ℝ) (wedge n), Forward i F.X c ∧ |u-c| < π

lemma Window.center (hn : 5 ≤ n) (h : Window i F u) (ht : incident i k t)
    (ht' : Forward i F.X t) : |u-t| < π := by
  obtain ⟨h₀,c,hc,h₁,h₂⟩ := h
  exact change_base h₀ ht' h₁ h₂ (spread hn (ht.range hn) hc)

lemma Window.step (hn : 5 ≤ n) (h : Window i F u) (ht : incident i k t)
    (ht' : Forward i F.X t) (he : ∀ p q, reflect 0 k (F.speed p q) = G.speed p q)
    (hg : Forward i G.X (2*t-u)) : Window i G (2*t-u) := by
  refine ⟨hg,t,ht.range hn,ht.forward hn ht' he,?_⟩
  rw [show 2*t-u-t=-(u-t) by ring,abs_neg]
  exact h.center hn ht ht'

lemma incident.same (hn : 5 ≤ n) (ht : incident i k t) (u : ℝ) :
    SameProng (wedge n) u (2*t-u) := by
  rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩
  · rw [mul_zero,zero_sub]
    exact SameProng.neg rfl
  · exact SameProng.back (wedge_pos hn) rfl

lemma conclude (hn : 5 ≤ n) (hK : Regular n K) (hi : M.start = i)
    (hm : M.word = [] ∨ Trajectory K M 0) (hl : 0 < l)
    (he : outgoing M = l • turn t (side i))
    {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) (wedge n)) (ht : |t-c| < π)
    (hp : SameProng (wedge n) u t) : Projected n K u l := by
  have hh : M.length 0 = l := by
    change ‖outgoing M‖ = l
    rw [he,norm_smul,turn_norm,side_unit (by omega),mul_one,Real.norm_eq_abs,abs_of_pos hl]
  obtain ⟨hb,h₀,h₁⟩ := launch_info hn hK hm
  rw [hh,hi,he] at h₀
  have ht' := turn_unique hn i (smul_right_injective Plane hl.ne' h₀) ht (spread hn hb hc)
  rw [← hh]
  exact h₁ u (by rwa [← ht'])

lemma last_reflection (hn : 5 ≤ n) (hK : Regular n K) (hi : M.start = i)
    (hm : M.word = [] ∨ Trajectory K M 0) (hl : 0 < l)
    (he : outgoing M = reflect 0 k (l • turn u (side i)))
    (h : Window i F u) (ht : incident i k t) (ht' : Forward i F.X t)
    {b : ℝ} (hp : SameProng (wedge n) b u) : Projected n K b l := by
  rw [ht.reflect_turn hn] at he
  apply conclude hn hK hi hm hl he (ht.range hn)
  · rw [show 2*t-u-t=-(u-t) by ring,abs_neg]
    exact h.center hn ht ht'
  · exact Eq.trans hp (ht.same hn u)

theorem projected (hn : 5 ≤ n) (hK : Regular n K) (hF : Has n j a F)
    (hi : M.start = i) (hm : M.word = [] ∨ Trajectory K M 0)
    (hl : 0 < l) (hx : 0 < x) (he : F.speed x z = l • turn u (side i))
    (h : Window i F u) {b : ℝ} (hp : SameProng (wedge n) b u)
    (ho : Launched n j a F i x z (outgoing M)) : Projected n K b l := by
  have H := regular (show 3 ≤ n by omega) hK
  rcases ho with ho|⟨k,s,hs,hk,ho⟩
  · obtain ⟨_,c,hc,_,ht⟩ := h
    exact conclude hn hK hi hm hl (ho.trans he) hc ht hp
  obtain ⟨t,ht,ht'⟩ := first_wall hn H hF hs hk
  rcases ho with ho|⟨G,q,hG,hvel,hq,ho⟩
  · rw [he] at ho
    exact last_reflection hn hK hi hm hl ho h ht ht' hp
  have hg : G.speed x z = l • turn (2*t-u) (side i) := by
    rw [← hvel,he,ht.reflect_turn hn]
  have hw := h.step hn ht ht' hvel (forward_speed hn hG hx hl hg)
  obtain ⟨t',he',hf'⟩ := first_wall hn H hG hs hq
  rw [hg] at ho
  exact last_reflection hn hK hi hm hl ho hw he' hf' (Eq.trans hp (ht.same hn u))

end Polygon.Transfer.Shear.Axis.Strips.Sector

