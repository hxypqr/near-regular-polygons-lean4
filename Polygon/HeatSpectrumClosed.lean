import Polygon.HeatSpectrumHits
import Polygon.OrbitCoincideChoose
import Polygon.OrbitCoincideModel
import Polygon.OrbitUniqueMarked
import Polygon.OrbitHitActual

/-! # The inverse conclusions at all orders

Choose the time subdivision fine enough to separate the finitely many
physical trajectories. The marked families and the hexagon table use
different equivalence relations on the observations. The support theorems
supply the single time cluster needed in both cases.
-/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open OrbitMark OrbitFactor Hexagon Hexagon.Physical Hexagon.Packet
variable {R : Body}

/-- The twelve trials use the anchored, directed table of size 48. -/
theorem hex_all_hits (hn : 3 ≤ 6) (hR : Regular 6 R) : HexHits hn hR := by
  intro j
  letI : Fact (0 < baseLength (trials j)) := ⟨(Hexagon.Physical.family (trials_pos j)).pos⟩
  obtain ⟨U,A,⟨hf,ha⟩,hs⟩ := Scan.fine_hex (hn:=hn) (hR:=hR) j
  exact ⟨U,A,hf,ha,Scan.hex_hits U.hex_models ha hs (Hit.rigid_hex hR j)⟩

end Polygon.Transfer.NormalForm.Sectors.Unfold

namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order NormalForm.Sectors NormalForm.Sectors.Unfold
variable {n : ℕ} [NeZero n] {K : Body} {W : Bool → Word ↥(space n)}

/-- The choice of a separating scan has no degree restriction. -/
theorem all_markings {h₅ : 5 ≤ n} {hK : Regular n K} {r k : ℕ} [NeZero r]
    {S : Shear.Selection n (canonical h₅).available (Fin r)}
    {O : Fin k → Shear.Order n r (Fin r)}
    (hn : 3 ≤ n) (I : IsolatedWindow h₅ hK S O)
    (hr : 3 ≤ r) (hk : 0 < k) (hg : ∀ i, (O i).legal S.F) :
    let B := Shear.Order.family O S h₅ hr hk hg
    ∃ (U : Scan hn hK B) (A : PhysicalSamples B U.Q U.radius U.grid.clock),
      Stage.Tracked A ∧ U.Registered A ∧
        U.Hits A.ordered (A.origins U.grid.Y) (Mark.Cyclic h₅ S O) := by
  intro B
  letI : Fact (0 < B.L) := ⟨B.pos⟩
  obtain ⟨U,A,⟨ha,hb⟩,hs⟩ := Scan.fine_general (hn:=hn) I hr hk hg
  have hm : U.Models := Scan.models I hr hk hg U
  exact ⟨U,A,ha,⟨ha.fitted,hb⟩,
    Scan.physical_hits hm ha hs (Hit.rigid_general h₅ S O hr hk hg)⟩

/-- Each isolated catalogue admits one tracked scan with the cyclic
marking relation, simultaneously for all its retained words. -/
theorem all_hits (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) : HitData h₅ h₆ H hn hK := by
  intro d _ _ _ _ _ S _ k O hk hg _ I
  exact all_markings hn I (by omega) hk hg

end Polygon.Transfer.Shear.Core.Arms

namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors.Unfold
variable {n : ℕ} {R : Body} {b : ℝ}

theorem hexagon_all_complete (hR : Regular 6 R) (hb : 0 < b) :
    InverseConclusions 6 R 24 b :=
  hexagon_hits_complete hR hb (hex_all_hits (by decide) hR)

/-- Rigidity, fixed finite observations and the sharp heat exponent for
every order, with an arbitrary convex competitor. -/
theorem all_complete (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b) :
    InverseConclusions n R (4*n) b := by
  letI : NeZero n := ⟨by omega⟩
  exact hits_complete hn hR hb (fun e => hex_all_hits (by decide) (e ▸ hR : Regular 6 R))
    (fun h₅ h₆ => Arms.all_hits h₅ h₆ (Arms.physicalWords_spec h₅) hn hR)

open Metric Set

/-- Equality of the entire Dirichlet spectrum, with an arbitrary convex competitor. -/
theorem all_rigidity (hn : 3 ≤ n) (hR : Regular n R) :
    ∃ ε > 0, ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j : ℕ, eigen P j = eigen K j) → ∃ e : Plane ≃ᵢ Plane, e '' P.pts = K.pts := by
  obtain ⟨ε,hε,h⟩ := (all_complete hn hR zero_lt_one).1
  exact ⟨ε,hε,fun P K hp hx he => h P K hp hx (funext he)⟩

/-- At high orders the endpoint exponent is attained, with either kind of finite data. -/
theorem high_fixed (hn : 5 ≤ n) (hR : Regular n R) (hb : 0 < b) :
    ∃ t : Fin (4*n) → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
    ∃ J : ℕ, 0 < J ∧ ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ P K : Body, NGon n P → gap P R < r → ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
      ((∀ i, |heat P (t i) - heat K (t i)| ≤ δ) ∨
       (∀ j < J, |eigen P j - eigen K j| ≤ δ)) →
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ^(1/(n:ℝ)) := by
  obtain ⟨t,hi,ht,J,hJ,h⟩ := (all_complete (by omega) hR hb).2.1
  exact ⟨t,hi,ht,J,hJ,h _ (sharp_exponent hn)⟩

end Polygon
