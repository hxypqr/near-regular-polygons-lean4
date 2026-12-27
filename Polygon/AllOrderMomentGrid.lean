import Polygon.AllOrderMomentChain
import Polygon.TailMarked

/-! # Arbitrary-order geometric detection on the full marked slice

The side poles and the final chord are evaluated against an arbitrary
invariant functional. All products of homogeneous polynomials are retained.
The number of mirror copies is the requested degree.
-/
noncomputable section
namespace Polygon.Transfer
open Real Filter Topology Module OrbitMark OrbitMark.Closing OrbitFactor Wave

variable {n d : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {Λ : Dual ℝ (space n → ℝ)} {u : ℝ} {target : space n → ℝ}

theorem Layout.side (C : Layout hn hR d u target) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (hu : Mirror.Generic u) (hwave : KillsBands hn hR d Λ) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Λ (Wave.moment (fun i =>
      Pole.chord (beta n) (Closing.amplitude n) (M n) u
        (if i ∈ C.survivors then 1/2 else -1/2) t) (C.path t 0) d) = 0 := by
  obtain ⟨hm,hβ,hs⟩ := beta_spec h₅
  have hc : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ContinuousAt
      (fun s => Pole.approaching (beta n) (Closing.amplitude n) (M n) u
        (if i ∈ C.survivors then 1/2 else -1/2) t s) 0 :=
    eventually_all.mpr fun i => Pole.approaching_continuous hm hβ hs _ _ _
  filter_upwards [C.wraps,C.paths,hc] with t h hx ht
  refine residue_zero (c:=OrbitMark.Closing.Contact.normal n)
    (W:=fun s i => Pole.link (beta n) (Closing.amplitude n) u (u+1+s) *
      Pole.approaching (beta n) (Closing.amplitude n) (M n) u
        (if i ∈ C.survivors then 1/2 else -1/2) t s)
    (ξ:=C.path t) (h.mono fun s hs' => hs'.annihilate h₅ h₆ hwave) ?_
    (fun i x => (hx i x).tendsto.mono_left nhdsWithin_le_nhds)
  intro i
  have hd := (OrbitMark.Closing.Contact.left h₅ h₆ hu .same).mul
    ((ht i).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [OrbitMark.Closing.Contact.factor, if_true, one_mul, mul_assoc,
    Pole.approaching_zero] using hd

theorem Layout.isolate (C : Layout hn hR d u target) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (hu : Mirror.Generic u) (hΛ : ∀ f (g : DihedralGroup n), Λ (f ∘ action n g) = Λ f)
    (hwave : KillsBands hn hR d Λ) : Λ (fun x => target x ^ d) = 0 := by
  obtain ⟨hm,hβ,hs⟩ := beta_spec h₅
  have h₀ : cos (beta n*(u+1+u)) ≠ cos (beta n) := by
    rw [show u+1+u = 2*u+(1:ℤ) by push_cast;ring];exact pole_free h₅ hu 1
  have h₁ : cos (beta n*(u+1+1+(u+1))) ≠ cos (beta n) := by
    rw [show u+1+1+(u+1) = 2*u+(3:ℤ) by push_cast;ring];exact pole_free h₅ hu 3
  have h₂ : cos (beta n*(u+1+(u+1))) ≠ cos (beta n) := by
    rw [show u+1+(u+1) = 2*u+(2:ℤ) by push_cast;ring];exact pole_free h₅ hu 2
  let a := Pole.residue (beta n) (Closing.amplitude n) ^ 2
  let v := fun i => if i ∈ C.survivors then a else 0
  have hv : Λ (Wave.moment v (C.path 0 0) d) = 0 := by
    refine residue_zero (c:=fun t => t^2)
      (W:=fun t i => Pole.chord (beta n) (Closing.amplitude n) (M n) u
        (if i ∈ C.survivors then 1/2 else -1/2) t)
      (ξ:=fun t => C.path t 0) (C.side h₅ h₆ hu hwave) ?_
      (fun i x => (C.ends i x).tendsto.mono_left nhdsWithin_le_nhds)
    intro i
    by_cases hi : i ∈ C.survivors
    · simp only [v,if_pos hi]
      exact Pole.chord_double hm hβ hs h₀ h₁
    · simp only [v,if_neg hi]
      exact Pole.chord_other hm hβ hs h₂
  have ha : 0 < a := sq_pos_of_ne_zero (Pole.residue_ne_zero hβ hs (amplitude_nonzero h₅))
  have hp : 0 < ∑ i, v i := by
    obtain ⟨i,hi⟩ := C.occurs
    exact Finset.sum_pos' (fun j _ => by unfold v; split <;> positivity)
      ⟨i,Finset.mem_univ i,by simpa [v,hi] using ha⟩
  rw [Wave.apply_moment] at hv
  apply (mul_eq_zero.mp (show (∑ i, v i) * Λ (fun x => target x ^ d) = 0 from ?_)).resolve_left hp.ne'
  rw [Finset.sum_mul, ← hv]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ C.survivors
  · obtain ⟨P,hP⟩ := C.placement i hi
    obtain ⟨g,hg⟩ := P.aligned h₅
    have he : Wave.power d (C.path 0 0 i) = (fun x => target x ^ d) ∘ action n g⁻¹ := by
      funext x
      simp only [Wave.power, hP g hg, Function.comp_apply]
    rw [Wave.symbol, he, hΛ]
  · simp [v,hi]

theorem BandAt.powers (h : BandAt hn hR d) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (hΛ : ∀ f (g : DihedralGroup n), Λ (f ∘ action n g) = Λ f)
    (hwave : KillsBands hn hR d Λ) (η : Dual ℝ ↥(space n)) :
    Λ (fun x => η x ^ d) = 0 := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨c,hc⟩ := (D.toDevelopment.family h₅).configuration hn h₅ h₆ d
    (fun ζ => Wave.symbol Λ d ζ = 0) (by
      intro b u hv choice
      obtain ⟨C⟩ := hD b u hv choice
      have hx := (C.residues.residues.layout (Tail.marked_estimates hn hR)).isolate
        h₅ h₆ hv.2.2 hΛ hwave
      simp only [D.target_eq hn h₅] at hx
      exact hx)
  exact Mirror.interpolate h₅ h₆ c.generic c.transverse (Wave.symbol_degree Λ d) c.copies
    (Wave.symbol_homogeneous Λ d) hc η

end Polygon.Transfer
