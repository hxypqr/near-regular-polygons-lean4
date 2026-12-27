import Polygon.OrbitEdgeLink
import Polygon.OrbitEdgeResidue

/-! # Three uncompressed exterior links

For the two surviving side blocks and the chord, the first parameter s
moves the second side off the divisor v = u + 1. The second parameter t
moves the chord off its double pole. The two limits occur in this order.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Real Module Filter Topology Wave OrbitFactor

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]
    {A : Invariants n ι} {a : ℝ → Row ι} {d : ℕ} {u : ℝ} {ζ : Dual ℝ ↥(space n)}

def movingWeight {m : ℕ} (n : ℕ) (u t s : ℝ)
    (survivors : Finset (Fin m)) (g : Fin m → ℝ) (i : Fin m) :=
  g i * Pole.approaching (beta n) (amplitude n) (M n) u
    (if i ∈ survivors then 1/2 else -1/2) t s

def consecutive (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousAt (fun t => f t 0) 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ), ContinuousAt (f t) 0

structure Triple (A : Invariants n ι) (a : ℝ → Row ι) (d : ℕ) (u : ℝ)
    (target : space n → ℝ) where
  count : ℕ
  survivors : Finset (Fin count)
  regular : ℝ → ℝ → Fin count → ℝ
  path : ℝ → ℝ → Fin count → Dual ℝ ↥(space n)
  remainder : ℝ → ℝ → space n → ℝ
  relation : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
    A.presentationMap.project (fun x => Pole.link (beta n) (amplitude n) u (u+1+s) *
      moment (movingWeight n u t s survivors (regular t s)) (path t s) d x +
      remainder t s x) ∈ cycleSpan A.presentationMap a d
  low : ∀ t s, Grid.Degree d (remainder t s)
  bounded : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ x, ContinuousAt (fun s => remainder t s x) 0
  factors : ∀ i, consecutive (fun t s => regular t s i)
  paths : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i x, ContinuousAt (fun s => path t s i x) 0
  ends : ∀ i x, ContinuousAt (fun t => path t 0 i x) 0
  sign : ∃ c : ℝ, (∀ i ∈ survivors, 0 ≤ c*regular 0 0 i) ∧ ∃ i ∈ survivors, 0 < c*regular 0 0 i
  placement : ∀ i ∈ survivors, ∃ g, ∀ x, path 0 0 i x = target (action n g x)

namespace Triple
variable {target : space n → ℝ} (C : Triple A a d u target)

theorem first (hn : 5 ≤ n) (hu : Mirror.Generic u) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), A.presentationMap.project
      (moment (lastWeight (beta n) (amplitude n) (M n) u (fun i => i ∈ C.survivors)
        (fun t => C.regular t 0) t) (C.path t 0) d) ∈ cycleSpan A.presentationMap a d := by
  obtain ⟨hm,hβ,hs⟩ := beta_spec hn
  have hp : cos (beta n * (u+1+u)) ≠ cos (beta n) := by
    rw [show u+1+u = 2*u+(1:ℤ) by push_cast;ring]
    exact pole_free hn hu 1
  have hc : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ContinuousAt
      (fun s => movingWeight n u t s C.survivors (C.regular t s) i) 0 := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(C.factors i).2, Pole.approaching_continuous hm hβ hs (amplitude n) u
      (if i ∈ C.survivors then 1/2 else -1/2)] with t hr ht
    exact hr.mul ht
  filter_upwards [C.relation,C.bounded,C.paths,hc] with t hr hb hx ht
  let B := fun s => moment (movingWeight n u t s C.survivors (C.regular t s)) (C.path t s) d
  have he : lastWeight (beta n) (amplitude n) (M n) u (fun i => i ∈ C.survivors)
      (fun t => C.regular t 0) t = movingWeight n u t 0 C.survivors (C.regular t 0) := by
    funext i
    rw [lastWeight,movingWeight,Pole.approaching_zero]
  rw [he]
  refine side_residue (B:=B) (R:=C.remainder t) hβ hs (amplitude_nonzero hn) hp
    (fun _ => moment_degree _ _ _) (C.low t) ?_ ?_ hr
  · intro x
    exact tendsto_finsetSum Finset.univ fun i _ => ((ht i).mul ((hx i x).pow d)).tendsto
  · intro x
    have h := (continuousAt_id.mul (hb x)).tendsto
    simpa only [Pi.mul_def,id_eq,zero_mul] using h.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))

def residues (hn : 5 ≤ n) (hu : Mirror.Generic u) (he : ∀ x, target x = ζ x) :
    Residues A a d u ζ where
  count := C.count
  survivors := C.survivors
  regular t := C.regular t 0
  path t := C.path t 0
  leading := C.regular 0 0
  limiting := C.path 0 0
  relation := C.first hn hu
  weight_limit i := (C.factors i).1.tendsto.mono_left nhdsWithin_le_nhds
  covector_limit i x := (C.ends i x).tendsto.mono_left nhdsWithin_le_nhds
  sign := C.sign
  placement i hi := by
    obtain ⟨g,hg⟩ := C.placement i hi
    exact ⟨g,LinearMap.ext fun x => (hg x).trans (he _)⟩

end Triple
end Closing
end OrbitMark
end Polygon
