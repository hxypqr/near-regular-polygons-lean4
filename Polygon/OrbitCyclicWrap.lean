import Polygon.OrbitCyclicProduct
import Polygon.OrbitHexWaveLeaves

/-! # Two residues on the angular product of a labelled cyclic order -/
noncomputable section
namespace Polygon.Transfer
open Filter Topology Module Tail Wave OrbitMark OrbitMark.Closing OrbitFactor
open scoped Classical

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {d l m : ℕ} {ι : Type} [Fintype ι] {a b c : ι}

theorem BandProof.cyclic (h₅ : 5 ≤ n) (hl : 4 ≤ l) (D : Fin m → CyclicArms ι l)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {u : ℝ} (hu : Mirror.Generic u)
    (G : ℝ → ℝ → Fin m → ι × ι → ℝ)
    (ξ : ℝ → ℝ → Fin m → Dual ℝ ↥(space n))
    (h₁ : ∀ t s i, (D i).OnSide n (G t s i) a b u (u+1+s))
    (h₂ : ∀ t s i, (D i).OnSide n (G t s i) b c (u+1+s) (u+t))
    (h₃ : ∀ t s i, (D i).OnSide n (G t s i) a c u (u+t))
    (hg : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ∀ e ∉ CyclicArms.six a b c,
      ContinuousAt (fun s => G t s i e) 0)
    (hg' : ∀ i, ∀ e ∉ CyclicArms.six a b c, ContinuousAt (fun t => G t 0 i e) 0)
    (hx : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i x, ContinuousAt (fun s => ξ t s i x) 0)
    (hx' : ∀ i x, ContinuousAt (fun t => ξ t 0 i x) 0)
    (hw : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
      BandProof hn hR d (moment (fun i => ∏ e, G t s i e) (ξ t s) d)) :
    BandProof hn hR d (moment (fun i => if (D i).survives a b c then
      CyclicArms.exterior a b c (G 0 0 i) else 0) (ξ 0 0) d) := by
  let E (t s : ℝ) (i : Fin m) := CyclicArms.exterior a b c (G t s i)
  have he : (fun i => if (D i).survives a b c then
      CyclicArms.exterior a b c (G 0 0 i) else 0) =
      (CyclicArms.junction hl D a b c hac).retained (E 0 0) :=
    funext fun i => (CyclicArms.retained hl D hac (b := b) (E 0 0) i).symm
  rw [he]
  refine BandProof.wrap _ hu (g := E) ?_ ?_ hx hx' hw ?_
  · filter_upwards [hg] with t ht
    intro i
    exact tendsto_finsetProd (f := fun e s => G t s i e) (a := G t 0 i) (Finset.univ \ CyclicArms.six a b c) fun e h => ht i e (Finset.mem_sdiff.mp h).2
  · intro i
    exact tendsto_finsetProd (f := fun e t => G t 0 i e) (a := G 0 0 i) (Finset.univ \ CyclicArms.six a b c) fun e h => hg' i e (Finset.mem_sdiff.mp h).2
  · intro t s h
    rw [CyclicArms.product_junction hl h₅ D hab hbc hac u t s (G t s)
      (h₁ t s) (h₂ t s) (h₃ t s)] at h
    exact h

end Polygon.Transfer
