import Polygon.OrbitSquareDomainExchange
import Polygon.OrbitSquareDomainLoad
import Polygon.OrbitSquareIntegralFirst

/-! Both first-variation sources as bounded functionals on the physical
Dirichlet space. Their Fourier coefficients are the explicit rational entries. -/

noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Tail.Physical
variable {R : Body} {m n i j : ℕ}

def sourceLoad (R : Body) (m n : ℕ) : H R →L[ℝ] ℝ :=
  load R (source m n) (source_cont m n)

def swapLoad (R : Body) (m n : ℕ) : H R →L[ℝ] ℝ :=
  load R (source m n ∘ exchange) ((source_cont m n).comp exchange_continuous)

lemma sourceLoad_apply (m n : ℕ) (v : H R) :
    sourceLoad R m n v = ∫ p in R.pts, source m n p * embed R v p :=
  load_apply _ _ _ _

lemma swapLoad_apply (m n : ℕ) (v : H R) :
    swapLoad R m n v = ∫ p in R.pts, source m n (exchange p) * embed R v p :=
  load_apply _ _ _ _

lemma swap_formula (m n : ℕ) (p : Plane) :
    source m n (exchange p) = 4 * (Sine.center (X p) *
      deriv (fun y => deriv (fun t => Sine.tensor m n (t, X p)) y) (Y p) +
      Sine.center (Y p) * deriv (fun x => deriv (fun t => Sine.tensor m n (t, x)) (Y p)) (X p)) := by
  rw [source_formula, X_exchange, Y_exchange]

theorem sourceLoad_first (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n)
    (hi : 0 < i) (j : ℕ) :
    sourceLoad R m n (mode hR i j) = firstVariation m n i j := by
  rw [sourceLoad, load_mode, source_wave hR hm hn hi]

theorem swapLoad_first (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n)
    (i : ℕ) (hj : 0 < j) :
    swapLoad R m n (mode hR i j) = firstVariation m n j i := by
  rw [swapLoad, load_mode]
  exact (exchange_wave hR (source m n) i j).trans (source_wave hR hm hn hj i)

theorem sourceLoad_mode (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (k : Mode) :
    sourceLoad R m n (mode hR (k.1+1) (k.2+1)) = modeCoeff m n k :=
  sourceLoad_first hR hm hn (Nat.succ_pos _) _

theorem swapLoad_mode (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (k : Mode) :
    swapLoad R m n (mode hR (k.1+1) (k.2+1)) = modeCoeff m n k.swap :=
  swapLoad_first hR hm hn _ (Nat.succ_pos _)

/-- Applied to fₘₙ, the y-displacement has switched frequency indices. -/
theorem combined_mode (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n)
    (u v : ℝ) (k : Mode) :
    (u • sourceLoad R m n + v • swapLoad R n m) (mode hR (k.1+1) (k.2+1)) =
      u * modeCoeff m n k + v * modeCoeff n m k.swap := by
  change u * sourceLoad R m n (mode hR (k.1+1) (k.2+1)) +
    v * swapLoad R n m (mode hR (k.1+1) (k.2+1)) = _
  rw [sourceLoad_mode hR hm hn k, swapLoad_mode hR hn hm k]

end Polygon.Square.Domain
