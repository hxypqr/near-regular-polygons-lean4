import Polygon.OrbitSquareDomainLap
import Polygon.OrbitSquareDomainMode
import Polygon.OrbitSquareDomainWeak

/-! The Dirichlet modes of the physical regular square. -/

noncomputable section
namespace Polygon.Square.Domain
open Real Tail.Physical
open scoped RealInnerProductSpace

variable {R : Body}

theorem mode_weak (hR : Regular 4 R) (m n : ℕ) (v : H R) :
    ⟪mode hR m n,v⟫ = (π^2 * ((m:ℝ)^2 + (n:ℝ)^2)) *
      ⟪embed R (mode hR m n),embed R v⟫ :=
  weak_of_classical (wave_smooth m n) (mode_embed hR m n) (fun p _ => lap_wave m n p) v

end Polygon.Square.Domain
