import Polygon.OrbitStageFixed

/-! # Prescribed centres

If a word admits an aligned record on its support, the centre can be
chosen on the same closed set of aligned records. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

theorem uniform_code (hℓ : 0 < ℓ) (ρ : Accuracy P)
    (hρ : ∀ S e X, Reference P ℓ S e X → 0 < ρ S e X) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ S e u X, Encoded P ℓ S e u X →
      ∃ V, Encoded P ℓ S e u V ∧ 4*η < ρ S e V ∧ dist X V < ρ S e V / 2 := by
  apply eventually_all.mpr
  intro S
  apply eventually_all.mpr
  intro e
  apply eventually_all.mpr
  intro u
  change ∀ᶠ η in 𝓝 (0:ℝ), ∀ X ∈ {X | Encoded P ℓ S e u X},
    ∃ V, Encoded P ℓ S e u V ∧ 4*η < ρ S e V ∧ dist X V < ρ S e V / 2
  apply (encoded_compact hℓ P S e u).eventually_forall_of_forall_eventually
  intro X hX
  have hp := hρ S e X (Encoded.reference hX)
  have ha : ∀ᶠ y : ℝ × (Fin (S.degree+1) → Plane) in 𝓝 (0,X), 4*y.1 < ρ S e X :=
    (continuous_const.mul continuous_fst).continuousAt.eventually (gt_mem_nhds (by simpa using hp))
  have hb : ∀ᶠ y : ℝ × (Fin (S.degree+1) → Plane) in 𝓝 (0,X), dist y.2 X < ρ S e X / 2 :=
    (continuous_snd.dist continuous_const).continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hp))
  exact (ha.and hb).mono fun _ h => ⟨X,hX,h⟩

def HasCode (Y : Mesh P) (ℓ : ℝ) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :=
  ∃ u X, Encoded P ℓ S (Y.A.edge ∘ w) u X ∧ ∀ i, X i ∈ Y.A.supports (w i)

def Prescribed (Y : Mesh P) (Z : Slab) (ℓ η : ℝ) (ρ : Accuracy P) :=
  ∀ S w, HasCode Y ℓ S w → ∃ A : Spot Y Z ℓ η ρ S w, ¬ A.Varying

theorem prescribed (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (ρ : Accuracy P)
    (hρ : ∀ S e X, Reference P ℓ S e X → 0 < ρ S e X) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab},
      Y.ShortPair Z η → Prescribed Y Z ℓ η ρ := by
  filter_upwards [(uniform_code hℓ _ (scale_pos h₅ hℓ ρ hρ)).filter_mono nhdsWithin_le_nhds]
    with η hu Y Z hs S w hc
  obtain ⟨u,X,hX,hsup⟩ := hc
  obtain ⟨V,hv,hd,hnear⟩ := hu S _ u X hX
  have hx := hv.reference
  let d := scale h₅ hℓ ρ S (Y.A.edge ∘ w) V
  change 4 * η < d at hd
  change dist X V < d / 2 at hnear
  have hb : d ≤ (Mobile.width_exists h₅ hℓ hx).choose ∧ d ≤ P.radius/2 ∧
      d ≤ ρ S (Y.A.edge ∘ w) V := by
    unfold d
    rw [scale,dif_pos hx]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _⟩
  have hvc (i) : dist (Y.A.c (w i)) (V i) ≤ Y.ε + d/2 := by
    apply (dist_triangle _ (X i) _).trans
    rw [dist_comm _ (X i)]
    exact add_le_add (mem_closedBall.mp (Y.fine.support _ (hsup i)))
      ((dist_le_pi_dist X V i).trans hnear.le)
  have h1 := hs.1
  have h2 := Y.positive
  refine ⟨⟨h₅,hℓ,hs,V,hx,d,by linarith,hb.2.2,hb.1,?_,?_⟩,?_⟩
  · intro i
    rw [dist_comm]
    exact (hvc i).trans (by linarith [hb.2.1])
  · intro i y hy
    rw [mem_closedBall]
    exact (dist_triangle _ (Y.A.c (w i)) _).trans
      ((add_le_add (mem_closedBall.mp (Y.fine.support _ hy)) (hvc i)).trans (by linarith))
  obtain ⟨l,hl,hno⟩ := hv.stationary h₅ hℓ
  exact fun h => hno (h l hl)

end Stage
end Polygon.Transfer.NormalForm.Sectors
