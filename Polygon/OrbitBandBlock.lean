import Polygon.OrbitBandOutside

/-! # Replacing the central label by an entire block of labels

All parameters of the old block move together. Edges are removed only
after the two residues have been taken.
-/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real Filter Topology Set OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {a b c : Fin m} {p : Fin m → ℝ} {T : Finset (Fin m)}

def links (a : Fin m) (T : Finset (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun e => (e.1 = a ∧ e.2 ∈ T) ∨ (e.1 ∈ T ∧ e.2 = a)

@[simp] theorem mem_links {e : Fin m × Fin m} :
    e ∈ links a T ↔ (e.1 = a ∧ e.2 ∈ T) ∨ (e.1 ∈ T ∧ e.2 = a) := by
  simp [links]

def bridge (a c : Fin m) (T : Finset (Fin m)) :=
  links a T ∪ links c T ∪ {(a,c),(c,a)}

def slide (n : ℕ) (p : Fin m → ℝ) (T : Finset (Fin m)) (s : ℝ) (i : Fin m) :=
  p i + (if i ∈ T then step n else 0) * s

@[simp] theorem slide_zero (n : ℕ) (p : Fin m → ℝ) (T : Finset (Fin m)) :
    slide n p T 0 = p := by funext i; simp [slide]

def sweep (n : ℕ) (p : Fin m → ℝ) (T : Finset (Fin m)) (c : Fin m) (t s : ℝ) :=
  slide n (shift n p c t) T s

theorem SmoothAngles.slide {p : Fin m → ℝ} (h : SmoothAngles p) (n : ℕ) (T : Finset (Fin m)) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), SmoothAngles (Order.slide n p T s) := by
  apply eventually_all.mpr
  intro i
  have hg : ContinuousAt (fun s => sin (Order.slide n p T s i)) 0 := by
    unfold Order.slide
    fun_prop
  exact (hg.eventually_ne (by simpa using h i)).filter_mono nhdsWithin_le_nhds

variable {O : Order n r (Fin m)} {z : Fin m → Bool}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {E : Finset (Fin m × Fin m)}

theorem Test.slide_avoid (h₅ : 5 ≤ n) (e : Fin m × Fin m)
    (h : (e.1 ∈ T ↔ e.2 ∈ T) → O.Test z p e) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), O.Test z (slide n p T s) e := by
  by_cases he : O.cyclic.pos e.1 + 1 = O.cyclic.pos e.2
  swap
  · exact Eventually.of_forall fun _ h => (he h).elim
  let x := step n*O.y z p e.1
  let y := step n*O.x z p e.2
  let a : ℝ := if e.1 ∈ T then step n else 0
  let b : ℝ := if e.2 ∈ T then step n else 0
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℝ), SafeJoint n (x+a*t) (y+b*t) := by
    by_cases hs : e.1 ∈ T ↔ e.2 ∈ T
    · have h0 : SafeJoint n (x+a*0) (y+b*0) := by simpa using h hs he
      have hx : AnalyticOnNhd ℝ (fun t : ℝ => x+a*t) Set.univ :=
        analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)
      have hy : AnalyticOnNhd ℝ (fun t : ℝ => y+b*t) Set.univ :=
        analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)
      exact (punctured_ne_of_regular (u := 0) (coneDen_analytic n (hx.sub hy)) h0.1).and
        (punctured_ne_of_regular (u := 0) (coneDen_analytic n (hx.add hy)) h0.2)
    have hn := (step_pos n).ne'
    apply pair_avoid h₅
    all_goals
      by_cases h₁ : e.1 ∈ T <;> by_cases h₂ : e.2 ∈ T <;>
        simp [a,b,h₁,h₂,hn] at hs ⊢
  filter_upwards [hh] with t ht
  intro _
  unfold Order.y Order.x slide
  rw [(arg_shift _ _ _ _ _).2,(arg_shift _ _ _ _ _).1]
  exact ht

theorem Outside.sweep_first (h : Outside F D (E ∪ bridge a c T) p)
    (h₅ : 5 ≤ n) (hr : 4 ≤ r) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Outside F D (E ∪ links a T) (shift n p c t) := by
  apply h.insert h₅ hr c
  intro e he h₁ h₂
  simp only [bridge,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_links] at he ⊢
  rcases he with h | ((h | h) | h)
  · exact .inl h
  · exact .inr h
  · exact (h.elim (fun h => h₁ h.1) (fun h => h₂ h.2)).elim
  · rcases h with rfl | rfl
    · exact (h₂ rfl).elim
    · exact (h₁ rfl).elim

theorem Outside.sweep_second (h : Outside F D (E ∪ links a T) p)
    (h₅ : 5 ≤ n) (ha : a ∉ T) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), Outside F D E (slide n p T s) := by
  refine (h.1.slide n T).and ?_
  apply eventually_all.mpr
  intro l
  apply eventually_all.mpr
  intro e
  by_cases he : e ∈ E
  · exact Eventually.of_forall fun _ h => (h he).elim
  have hh (hs : e.1 ∈ T ↔ e.2 ∈ T) : e ∉ E ∪ links a T := by
    simp only [Finset.mem_union,mem_links]
    rintro (h|⟨h,h'⟩|⟨h',h⟩)
    · exact he h
    · exact ha (h ▸ hs.mpr h')
    · exact ha (h ▸ hs.mp h')
  exact (Test.slide_avoid h₅ e (fun hs => h.2 l e (hh hs))).mono fun _ h _ => h

end Polygon.Transfer.Shear.Order
