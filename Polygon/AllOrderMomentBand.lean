import Polygon.OrbitHexWaveLeaves

/-! # Fixed-order band input with no bound involving the number of sides -/
noncomputable section
namespace Polygon.Transfer
open Module OrbitMark OrbitMark.Closing OrbitFactor Wave

variable {n d : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

/-- A mirror grid for one prescribed order. The number of copies is allowed
to grow with that order. -/
def BandAt (hn : 3 ≤ n) (hR : Regular n R) (d : ℕ) : Prop :=
  ∃ D : Physical n, ∀ b u, D.toDevelopment.domain.valid b u →
    ∀ choice : Fin d → Mirror.Site n → ℤ, Nonempty (BandResidues hn hR d u (D.target hn b u choice))

theorem BandFormula.at_degree (h : BandFormula hn hR) (hd : 0 < d) (hk : d ≤ n) :
    BandAt hn hR d := h d hd hk

/-- The only analytic tests needed at order `d` are the oscillatory leaf estimates. -/
def KillsBands (hn : 3 ≤ n) (hR : Regular n R) (d : ℕ)
    (Λ : Dual ℝ (space n → ℝ)) : Prop :=
  ∀ (C : Cutoff) (r k : ℕ) (L amp phase : ℝ) (w : Fin k → ℝ)
    (ξ : Fin k → Dual ℝ ↥(space n)),
    Wave.Estimates (C.trace hn hR r d L amp phase) w ξ C.band d (5+(r:ℝ)/2) →
      Λ (moment w ξ d) = 0

end Polygon.Transfer
