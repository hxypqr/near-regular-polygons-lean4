import Polygon.OrbitDensityScaled
import Polygon.HeatSpectrumCore

/-! # Continuation of observations at variable normalization

The prefix argument of OrbitBandPrefix, OrbitBandSpecialize and OrbitBandRows
works for localized wave observations. After cancelling the common factor at
each isolated leaf, every continuation proceeds at the original normalization. -/
noncomputable section
namespace Polygon.Transfer
open Filter Topology Set Module Tail OrbitMark OrbitMark.Closing OrbitFactor Wave

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {d m : ℕ}

lemma Process.cancel {f : space n → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : Process hn hR d (c • f)) : Process hn hR d f := by
  simpa only [inv_smul_smul₀ hc] using Process.scale c⁻¹ h

theorem Process.prefixes (F : (ℕ → ℝ) → space n → ℝ)
    (good : ℕ → (ℕ → ℝ) → Prop)
    (step : ∀ k < m, ∀ p, good k p →
      ∃ (I : Set ℝ) (z : ℝ) (G : ℝ → space n → ℝ) (c : ℝ → ℝ),
        IsPreconnected I ∧ z ∈ I ∧ p k ∈ I ∧ c (p k) ≠ 0 ∧
        (∀ t ∈ I, Grid.Degree d (G t)) ∧
        (∀ x, AnalyticOnNhd ℝ (fun t => G t x) I) ∧
        G (p k) = c (p k) • F p ∧
        ∃ᶠ t in 𝓝[≠] z, t ∈ I ∧ good (k+1) (Function.update p k t) ∧
          G t = c t • F (Function.update p k t))
    (leaves : ∀ p, good m p → Process hn hR d (F p)) :
    ∀ p, good 0 p → Process hn hR d (F p) := by
  suffices aux : ∀ r k : ℕ, k + r = m → ∀ p, good k p → Process hn hR d (F p) from
    aux m 0 (zero_add m)
  intro r
  induction r with
  | zero =>
    intro k hk
    rw [Nat.add_zero] at hk
    subst k
    exact leaves
  | succ r ih =>
    intro k hk p hp
    obtain ⟨I,z,G,c,hI,hz,ht,hc,hd,ha,he,hb⟩ := step k (by omega) p hp
    apply Process.cancel hc
    rw [← he]
    let B := {t : ℝ | good (k+1) (Function.update p k t) ∧
      G t = c t • F (Function.update p k t)}
    refine Process.extend (f := G) (B := B) hI hz ht hd ha ?_ ?_
    · exact hb.mono fun _ h => ⟨h.2,h.1⟩
    · intro t h
      obtain ⟨ht',hG⟩ := h
      rw [hG]
      exact Process.scale _ (ih (k+1) (by omega) _ ht')

end Polygon.Transfer

namespace Polygon.Transfer
open Filter Topology Set Module OrbitMark OrbitFactor Wave

namespace Shear
open Unfolding

variable {n m d : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {A : Piece n → Prop} {F : ℕ → Label n A}

theorem Prefix.scaled_specialize (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    {good : (ℕ → ℝ) → Prop} (ha : Avoids good m)
    (f : (ℕ → ℝ) → space n → ℝ)
    (hd : ∀ p, Grid.Degree d (f p))
    (hc : ∀ k < m, ∀ p, good p → ClearAt (p k) (fun t => f (Function.update p k t)))
    (hw : ∀ p, Prefix F m p → good p → Process hn hR d (f p)) :
    ∀ p, good p → Process hn hR d (f p) := by
  intro p hp
  refine Process.prefixes (m := m) f (fun k p => Prefix F k p ∧ good p) ?_
    (fun p h => hw p h.1 h.2) p ⟨zero_prefix _ _,hp⟩
  intro k hk y hy
  obtain ⟨q,_,hu,hq⟩ := hc k hk y hy.2
  refine ⟨univ,0,fun t => q t • f (Function.update y k t),q,isPreconnected_univ,
    mem_univ _,mem_univ _,hu,fun t _ => .scale _ (hd _),hq,by simp,?_⟩
  exact ((hy.1.extend h₅ h₆).and_eventually (ha k hk y hy.2)).mono
    fun t h => ⟨mem_univ t,h,rfl⟩

theorem Prefix.scaled_continue_moment (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    {good : (ℕ → ℝ) → Prop} (ha : Avoids good m)
    {ι : Type} [Fintype ι] (w : (ℕ → ℝ) → ι → ℝ)
    (ξ : (ℕ → ℝ) → ι → Dual ℝ ↥(space n))
    (hc : ∀ k < m, ∀ p, good p → ∀ i,
      ClearAt (p k) (fun t (_ : Unit) => w (Function.update p k t) i))
    (hx : ∀ k < m, ∀ p, good p → ∀ i,
      ClearAt (p k) (fun t x => ξ (Function.update p k t) i x))
    (hw : ∀ p, Prefix F m p → good p → Process hn hR d (moment (w p) (ξ p) d)) :
    ∀ p, good p → Process hn hR d (moment (w p) (ξ p) d) := by
  refine Prefix.scaled_specialize h₅ h₆ ha (fun p => moment (w p) (ξ p) d)
    (fun p => moment_degree _ _ _) ?_ hw
  intro k hk p hp
  exact ClearAt.sum Finset.univ (f := fun i t x => w (Function.update p k t) i *
    (ξ (Function.update p k t) i x)^d) fun i _ =>
      ((hc k hk p hp i).comp (fun _ => ())).mul ((hx k hk p hp i).pow d)

end Shear
end Polygon.Transfer

namespace Polygon.Transfer.Shear
open Real Filter Topology Set Module OrbitMark OrbitMark.Closing
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}

namespace Order
variable (O : Order n r (Fin m)) (F : Fin m → Label n A)

variable (D : Fin k → Order n r (Fin m))

variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {d : ℕ}

theorem scaled_continuation (h₅ : 5 ≤ n) (h₆ : n ≠ 6) {G : ℕ → Label n A}
    (hw : ∀ p, Prefix G m p → RegularAt F D (angles p) →
      Process hn hR d (expression D F d (angles p))) :
    ∀ q, RegularAt F D q → Process hn hR d (expression D F d q) := by
  intro q hq
  let p : ℕ → ℝ := fun i => if hi : i < m then q ⟨i,hi⟩ else 0
  have he : angles p = q := funext fun i => by simp [angles,p,i.isLt]
  rw [← he] at hq ⊢
  exact Prefix.scaled_continue_moment h₅ h₆ (avoids_regular F D)
    (fun p i => ∏ e, (D i).factor (fun j => (F j).chord) (angles p) e)
    (fun p i => (D i).covector F (angles p))
    (fun _ hj _ hp i => (D i).clear_product _ h₅ (hp.2 i) hj)
    (fun j _ _ hp i => (D i).clear_covector F hp.1 j)
    hw p hq

end Order
end Polygon.Transfer.Shear
