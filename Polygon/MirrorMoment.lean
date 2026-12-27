import Polygon.MirrorSites
import Polygon.Moments

/-! From scalar identities for independent mirror choices to spanning heat rows.
Each string has `r` successive blocks of `n` depths. The two strings are indexed
by `Fin 2`. The remaining terms, including the closing chord, contribute `w`. -/
noncomputable section
namespace Polygon.Mirror
open Module

variable {E U : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup U] [Module ℝ U]
    {n : ℕ} [NeZero n] {D : Edges n E} {u : ℝ} {d r : ℕ} {H : Dual ℝ E → ℝ}
    {w : Dual ℝ E}

/-- Independent choices on consecutive blocks give exactly the repeated-grid sum. -/
lemma string_sum (D : Edges n E) (u : ℝ) (w : Dual ℝ E) (choice : Fin r → Site n → ℤ) :
    w + (∑ a, ∑ i : Site n, D.atDepth u i.1.val
      ((i.2.val:ℤ)+n*a.val) (choice a i)) = Copies.total (D.setting u) w choice := by
  simp only [Copies.total, Edges.setting, Edges.depth_period]

/-- In the even case the identities first propagate to the whole affine
hyperplane `{x | x e = w e}`, without using homogeneity. -/
theorem affine_even [FiniteDimensional ℝ E] (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    {e : E} (he : D.IsAlternatingVector e) (hH : Grid.Degree d H) (hr : d ≤ r)
    (hw : ∀ choice : Fin r → Site n → ℤ, H (Copies.total (D.setting u) w choice) = 0) :
    ∀ x : Dual ℝ E, x e = w e → H x = 0 := by
  let base : Site n → ℤ := fun _ => 0
  let p := Copies.initial (D.setting u) base w r
  have h := Copies.simplex (base := base) hH hr hw
  rw [D.moves_span, D.even_span hn h₆ hu he] at h
  intro x hx
  have hp : p e = w e := D.initial_apply hn h₆ hu he base w r
  have hz : x - p ∈ (ℝ ∙ e).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, LinearMap.sub_apply, hx, hp, sub_self, smul_zero]
  have h' : H (p+(x-p)) = 0 := h _ hz
  rwa [add_sub_cancel] at h'

/-- Homogeneity fills the missing direction when the fixed contribution
evaluates nontrivially on the alternating vector. -/
theorem interpolate [FiniteDimensional ℝ E] (hn : 5 ≤ n) (h₆ : n ≠ 6) (hu : Generic u)
    (hw : D.Transverse w) (hH : Grid.Degree d H) (hr : d ≤ r)
    (hd : ∀ (s : ℝ) (x : Dual ℝ E), H (s • x) = s^d * H x)
    (h : ∀ choice : Fin r → Site n → ℤ, H (Copies.total (D.setting u) w choice) = 0) :
    ∀ x, H x = 0 := by
  let base : Site n → ℤ := fun _ => 0
  apply Grid.homogeneous hH hd (D.generate hn h₆ hu base hw r)
  intro l hl hm
  obtain ⟨choice,hc⟩ := Copies.realize (D.setting u) base w r l (hl.trans hr) hm
  rw [← hc, h]

/-- Data of the top homogeneous polynomial and the two strings for a functional.
The generation and simplex conditions are proved below from the edge data. -/
structure Experiment (D : Edges n E) (L : Dual ℝ U) where
  d : ℕ
  H : Dual ℝ E → ℝ
  degree : Grid.Degree d H
  homogeneous : ∀ (s : ℝ) (x : Dual ℝ E), H (s • x) = s^d * H x
  detects : (∀ x, H x = 0) → L = 0
  u : ℝ
  generic : Generic u
  r : ℕ
  copies : d ≤ r
  w : Dual ℝ E
  transverse : D.Transverse w

namespace Experiment
variable {L : Dual ℝ U} (X : Experiment D L)

/-- Scalar identity needed at each independent choice of the diffraction shifts. -/
def Identities (a : ℝ → U) : Prop :=
  (∀ t, 0 < t → L (a t) = 0) → ∀ choice : Fin X.r → Site n → ℤ,
    X.H (X.w + ∑ b, ∑ i : Site n, D.atDepth X.u i.1.val
      ((i.2.val:ℤ)+n*b.val) (choice b i)) = 0

variable [FiniteDimensional ℝ E]

def toTest (hn : 5 ≤ n) (h₆ : n ≠ 6) (base : Site n → ℤ) : Test L (Dual ℝ E) where
  d := X.d
  H := X.H
  degree := X.degree
  homogeneous := X.homogeneous
  detects := X.detects
  p := Copies.initial (D.setting X.u) base X.w X.r
  shifts := Copies.moves (D.setting X.u) base
  generate := D.generate hn h₆ X.generic base X.transverse X.r

theorem moments (hn : 5 ≤ n) (h₆ : n ≠ 6) (base : Site n → ℤ)
    {a : ℝ → U} (h : X.Identities a) : Moments a (X.toTest hn h₆ base) := by
  intro ha l hl hm
  obtain ⟨choice,hc⟩ := Copies.realize (D.setting X.u) base X.w X.r l
    (Nat.le_trans hl X.copies) hm
  change X.H (Copies.initial (D.setting X.u) base X.w X.r + l.sum) = 0
  rw [← hc, ← string_sum]
  exact h ha choice

end Experiment

theorem heat_span [FiniteDimensional ℝ E] (hn : 5 ≤ n) (h₆ : n ≠ 6)
    (a : ℝ → U) (experiments : ∀ L : Dual ℝ U, L ≠ 0 → Experiment D L)
    (h : ∀ L hL, (experiments L hL).Identities a) :
    Submodule.span ℝ (a '' Set.Ioi 0) = ⊤ :=
  heat_rows a (fun L hL => (experiments L hL).toTest hn h₆ (fun _ => 0))
    (fun L hL => (experiments L hL).moments hn h₆ _ (h L hL))

/-- The ordinary span-two chord is an admissible fixed contribution on the
linearized regular polygon slice at every order covered by the mirror lemma. -/
theorem Tangent.chord_transverse (hn : 5 ≤ n) :
    (Tangent.data n).Transverse (Tangent.data n).chord := by
  rcases Nat.even_or_odd n with he | ho
  · have h := Tangent.alternating_is_vector hn he
    exact .inr ⟨_,h,(Tangent.data n).chord_ne_zero hn h⟩
  · exact .inl ho

end Polygon.Mirror

