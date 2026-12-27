import Polygon.OrbitWordParamConeJetUniform

/-! # Exact endpoint expansion with a smooth bounded remainder at every order -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

open Hexagon.Packet.Front (tail)
namespace Jet
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {F : X → ℝ → ℂ}

def endpoint (F : X → ℝ → ℂ) (k : ℕ) (x : X) := iteratedDeriv k (F x) 0

lemma time_smooth {z : X × ℝ} (hf : ContDiffAt ℝ ∞ (Function.uncurry F) z)
    (k : ℕ) : ContDiffAt ℝ ∞ (Function.uncurry (fun y => iteratedDeriv k (F y))) z := by
  induction k with
  | zero => simp only [iteratedDeriv_zero];exact hf
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact partial_smooth ih

lemma endpoint_smooth (hd : 0 < d)
    (hf : ∀ w ∈ S ×ˢ Icc 0 d, ContDiffAt ℝ ∞ (Function.uncurry F) w)
    (k : ℕ) {x : X} (hx : x ∈ S) : ContDiffAt ℝ ∞ (endpoint F k) x :=
  (time_smooth (hf (x,0) ⟨hx,le_rfl,hd.le⟩) k).comp x
    (f:=fun y => (y,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)

lemma time_end {g : ℝ → ℂ} (hg : g =ᶠ[𝓝 d] fun _ => 0) (k : ℕ) :
    iteratedDeriv k g =ᶠ[𝓝 d] fun _ => 0 := by
  induction k with
  | zero => rw [iteratedDeriv_zero];exact hg
  | succ k ih =>
    rw [iteratedDeriv_succ]
    filter_upwards [eventually_eventually_nhds.mpr ih] with t ht
    change iteratedDeriv k g =ᶠ[𝓝 t] fun _ => 0 at ht
    rw [ht.deriv_eq]
    simp

def rest (F : X → ℝ → ℂ) (d : ℝ) (k : ℕ) (q : ℝ) (x : X) :=
  endpoint F k x + tail (iteratedDeriv (k+1) (F x)) d q

lemma expansion (hd : 0 < d)
    (hf : ∀ w ∈ S ×ˢ Icc 0 d, ContDiffAt ℝ ∞ (Function.uncurry F) w)
    {x : X} (hx : x ∈ S) (he : F x =ᶠ[𝓝 d] fun _ => 0) {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    tail (F x) d q = tailSeries (endpoint F) k x q +
      (Complex.I/q)^(k+1) * rest F d k q x := by
  have hs (j : ℕ) : tail (iteratedDeriv j (F x)) d q = (Complex.I/q) * rest F d j q x := by
    have hj : ∀ t ∈ Icc 0 d, ContDiffAt ℝ ∞ (iteratedDeriv j (F x)) t := fun t ht =>
      (time_smooth (hf (x,t) ⟨hx,ht⟩) j).comp t (contDiffAt_const.prodMk contDiffAt_id)
    rw [tail_next hd hj (time_end he j).eq_of_nhds hq,rest,iteratedDeriv_succ]
    rfl
  induction k with
  | zero => simpa [tailSeries] using hs 0
  | succ k ih =>
    rw [ih,tailSeries,tailSeries,Finset.sum_range_succ]
    conv_lhs => rw [rest,hs (k+1)]
    ring

lemma uniform_rest [FiniteDimensional ℝ X] (hs : IsCompact S) (hd : 0 < d)
    (hf : ∀ w ∈ S ×ˢ Icc 0 d, ContDiffAt ℝ ∞ (Function.uncurry F) w)
    (k : ℕ) : Uniform S (rest F d k) :=
  (fixed hs (fun _ hx => endpoint_smooth hd hf k hx)).add
    (wave hs (F:=fun x => iteratedDeriv (k+1) (F x)) hd
      (fun z hz => time_smooth (hf z hz) (k+1)))

end Jet

end Polygon.Transfer.NormalForm.Cone.Slab
