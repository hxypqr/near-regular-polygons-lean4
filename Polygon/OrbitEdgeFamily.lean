import Polygon.OrbitEdgeParameter
import Polygon.WaveMirror

/-! # Selecting the chord and the two actual mirror strings

The free angular parameter is shared by every choice of shifts in the
two strings. Both central single sides have zero alternating variation.
The untwisted chord fixes the nonzero value of its polynomial numerator.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Real Set Module Polynomial

variable {n : ℕ} [NeZero n]

/-- Data of the length times its differential under the two shears.
No genericity of this differential is assumed. -/
structure Family (n : ℕ) [NeZero n] where
  domain : Domain n
  numerator : ℝ → ℝ → Dual ℝ ↥(space n)
  polynomial : ∀ x, ∃ d, Grid.Degree d (fun z : ℝ × ℝ => numerator z.1 z.2 x)
  origin : ∀ x, numerator 0 0 x = inner ℝ (chordVector n) (chordDelta n x)
  length : ℝ → ℝ → ℝ
  form : ℝ → ℝ → Dual ℝ ↥(space n)
  specialize : ∀ b u, domain.valid b u → ∀ x,
    numerator (outer n (domain.ratio b) u) b x = length b u * form b u x

variable (F : Family n) {hn : 3 ≤ n}

theorem Family.nonzero (h : 5 ≤ n) (he : Even n) :
    ∃ b u, F.domain.valid b u ∧ F.form b u (alternating hn) ≠ 0 := by
  let e := alternating hn
  obtain ⟨d,hd⟩ := F.polynomial e
  let Q := fun a b => F.numerator a b e
  have ha (b) : ∃ p : ℝ[X], ∀ a, p.eval a = Q a b := by
    obtain ⟨p,hp⟩ := hd.line (0,b) (1,0)
    exact ⟨p,fun a => by simpa [Q] using hp a⟩
  have hb : ∃ p : ℝ[X], ∀ b, p.eval b = Q 0 b := by
    obtain ⟨p,hp⟩ := hd.line (0,0) (0,1)
    exact ⟨p,fun b => by simpa [Q] using hp b⟩
  by_contra! hz
  have hh : Q 0 0 = 0 := F.domain.unique h Q ha hb (by
    intro b u hu
    rw [show Q _ _ = _ from F.specialize b u hu e,hz b u hu,mul_zero])
  have ht := (mirrorEdges hn).chord_ne_zero h (alternating_spec hn he)
  unfold Q at hh
  rw [F.origin,chord_inner hn] at hh
  exact mul_ne_zero (pow_ne_zero 2 (mul_pos (by norm_num) (cos_half_pos hn)).ne') ht hh

def Family.center (hn : 3 ≤ n) (c : Fin 2) (u : ℝ) : Dual ℝ ↥(space n) :=
  ((1:ℝ)/2) • (mirrorEdges hn).setting u (c,0) 0

def Family.fixed (hn : 3 ≤ n) (b u : ℝ) : Dual ℝ ↥(space n) :=
  F.form b u + ∑ c : Fin 2, Family.center hn c u

theorem Family.transverse (hn : 3 ≤ n) (h : 5 ≤ n) (h₆ : n ≠ 6) :
    ∃ b u, F.domain.valid b u ∧ (mirrorEdges hn).Transverse (F.fixed hn b u) := by
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨b,u,hv,hb⟩ := F.nonzero (hn:=hn) h he
    have ha := alternating_spec hn he
    refine ⟨b,u,hv,.inr ⟨_,ha,?_⟩⟩
    simpa only [Family.fixed,Family.center,LinearMap.add_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,(mirrorEdges hn).setting_zero h h₆ hv.2.2 ha,smul_zero,
      Finset.sum_const_zero,add_zero] using hb
  · obtain ⟨b,hb⟩ := F.domain.many_b.nonempty
    obtain ⟨u,hu⟩ := (valid_infinite _ (F.domain.many_u b hb)).nonempty
    exact ⟨b,u,⟨hb,hu⟩,.inl ho⟩

def Family.total (hn : 3 ≤ n) (b u : ℝ) {d : ℕ} (choice : Fin d → Mirror.Site n → ℤ) :=
  Mirror.Copies.total ((mirrorEdges hn).setting u) (F.fixed hn b u) choice

theorem Family.configuration (hn : 3 ≤ n) (h : 5 ≤ n) (h₆ : n ≠ 6) (d : ℕ)
    (P : Dual ℝ ↥(space n) → Prop)
    (hp : ∀ b u, F.domain.valid b u → ∀ choice : Fin d → Mirror.Site n → ℤ,
      P (F.total hn b u choice)) :
    ∃ c : Wave.Configuration (mirrorEdges hn) d, ∀ choice, P (c.total choice) := by
  obtain ⟨b,u,hv,ht⟩ := F.transverse hn h h₆
  exact ⟨⟨u,hv.2.2,d,le_rfl,F.fixed hn b u,ht⟩,hp b u hv⟩

end Closing
end OrbitMark
end Polygon
