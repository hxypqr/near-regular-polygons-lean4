import Polygon.OrbitBandClear
import Polygon.OrbitShearPrefix

/-! # From isolated physical twists to regular parameter values

Each new coordinate has its own accumulating sequence. Mixed choices
avoid every denominator that was nonzero at the regular target.
-/
noncomputable section
namespace Polygon.Transfer
open Filter Topology Set Module OrbitMark OrbitFactor Wave

theorem punctured_ne_of_regular {q : ℝ → ℝ} {u : ℝ} (h : AnalyticOnNhd ℝ q univ)
    (hu : q u ≠ 0) : ∀ᶠ t in 𝓝[≠] (0:ℝ), q t ≠ 0 := by
  by_contra he
  have hf : ∃ᶠ t in 𝓝[≠] (0:ℝ), q t = 0 := by
    simpa only [not_not] using not_eventually.mp he
  have hh : EqOn q (fun _ => 0) univ :=
    h.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_univ
      (mem_univ 0) hf
  exact hu (hh (mem_univ u))

namespace Shear
open Unfolding

variable {n m d : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {A : Piece n → Prop} {F : ℕ → Label n A}

def Avoids (good : (ℕ → ℝ) → Prop) (m : ℕ) :=
  ∀ k < m, ∀ p, good p → ∀ᶠ t in 𝓝[≠] (0:ℝ), good (Function.update p k t)

theorem Avoids.nonzero {q : (ℕ → ℝ) → ℝ}
    (h : ∀ k < m, ∀ p, AnalyticOnNhd ℝ (fun t => q (Function.update p k t)) univ) :
    Avoids (fun p => q p ≠ 0) m := by
  intro k hk p hp
  exact punctured_ne_of_regular (u := p k) (h k hk p) (by simpa using hp)

theorem Avoids.all {ι : Type*} [Finite ι] {good : ι → (ℕ → ℝ) → Prop}
    (h : ∀ i, Avoids (good i) m) : Avoids (fun p => ∀ i, good i p) m := by
  intro k hk p hp
  exact eventually_all.mpr fun i => h i k hk p (hp i)

theorem Prefix.specialize (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    {good : (ℕ → ℝ) → Prop} (ha : Avoids good m)
    (f : (ℕ → ℝ) → space n → ℝ)
    (hd : ∀ p, Grid.Degree d (f p))
    (hc : ∀ k < m, ∀ p, good p → ClearAt (p k) (fun t => f (Function.update p k t)))
    (hw : ∀ p, Prefix F m p → good p → BandProof hn hR d (f p)) :
    ∀ p, good p → BandProof hn hR d (f p) := by
  intro p hp
  refine BandProof.prefixes (m := m) f (fun k p => Prefix F k p ∧ good p) ?_
    (fun p h => hw p h.1 h.2) p ⟨zero_prefix _ _,hp⟩
  intro k hk y hy
  obtain ⟨q,_,hu,hq⟩ := hc k hk y hy.2
  refine ⟨univ,0,fun t => q t • f (Function.update y k t),q,isPreconnected_univ,
    mem_univ _,mem_univ _,hu,fun t _ => .scale _ (hd _),hq,by simp,?_⟩
  exact ((hy.1.extend h₅ h₆).and_eventually (ha k hk y hy.2)).mono
    fun t h => ⟨mem_univ t,h,rfl⟩

theorem Prefix.continue_moment (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    {good : (ℕ → ℝ) → Prop} (ha : Avoids good m)
    {ι : Type} [Fintype ι] (w : (ℕ → ℝ) → ι → ℝ)
    (ξ : (ℕ → ℝ) → ι → Dual ℝ ↥(space n))
    (hc : ∀ k < m, ∀ p, good p → ∀ i,
      ClearAt (p k) (fun t (_ : Unit) => w (Function.update p k t) i))
    (hx : ∀ k < m, ∀ p, good p → ∀ i,
      ClearAt (p k) (fun t x => ξ (Function.update p k t) i x))
    (hw : ∀ p, Prefix F m p → good p → BandProof hn hR d (moment (w p) (ξ p) d)) :
    ∀ p, good p → BandProof hn hR d (moment (w p) (ξ p) d) := by
  refine Prefix.specialize h₅ h₆ ha (fun p => moment (w p) (ξ p) d)
    (fun p => moment_degree _ _ _) ?_ hw
  intro k hk p hp
  exact ClearAt.sum Finset.univ (f := fun i t x => w (Function.update p k t) i *
    (ξ (Function.update p k t) i x)^d) fun i _ =>
      ((hc k hk p hp i).comp (fun _ => ())).mul ((hx k hk p hp i).pow d)

end Shear
end Polygon.Transfer
