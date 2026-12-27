import Polygon.OrbitWordCover

/-! # Wave leaves with the actual marked reflections

The spectral sum and its oscillatory phase, the normalization, the
signed lifted densities and the deformed lengths are fixed by the
words and the band. The two analytic estimates are explicitly stated
before passing to the linearized model.
-/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Finset OrbitMark OrbitFactor Wave

variable {n r k d : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

namespace CircuitFamily

variable (B : CircuitFamily n r k)

def W (i : Fin k) := (B.circuits i).W
def length (i : Fin k) := totalLength (B.circuits i).legs
def first (i : Fin k) := (fderiv ℝ (B.length i) 0).toLinearMap

def paths (hn : 3 ≤ n) : Paths n k :=
  Paths.ofLegs hn (fun i => (B.circuits i).legs) B.W B.L B.common

theorem lengths (hn : 3 ≤ n) (i : Fin k) (x : space n) :
    HasDerivAt (fun t : ℝ => B.length i (t • x)) (B.first i x) 0 :=
  (B.paths hn).first i x

def bandTrace (hn : 3 ≤ n) (hR : Regular n R) (b : Cutoff) (d : ℕ) :=
  b.trace hn hR r d B.L (normalize r B.L) (correction r)

structure Bounds (hn : 3 ≤ n) (hR : Regular n R) (b : Cutoff) (d : ℕ) : Prop where
  stationary : ∀ x, Wave.Small (fun h =>
    B.bandTrace hn hR b d h ∘ line x - B.leading b d x h)
  derivative : ∀ x, Wave.Loss (5+(r:ℝ)/2)
    (fun h => B.bandTrace hn hR b d h ∘ line x)

variable {B : CircuitFamily n r k} {b : Cutoff}

def Bounds.localized (hb : B.Bounds hn hR b d) : Localized hn hR d (B.paths hn) where
  cut := b
  amp := normalize r B.L
  phase := correction r
  stationary x := by
    have he := hb.stationary x
    rw [B.leading_eq] at he
    exact he
  loss := hb.derivative

theorem Bounds.process (hb : B.Bounds hn hR b d) :
    Process hn hR d (moment B.W B.first d) :=
  .cycle (B.paths hn) hb.localized

end CircuitFamily
end Transfer
end Polygon
