import Polygon.OrbitRouteClassify
import Polygon.OrbitSpatialSlotDichotomy
import Polygon.OrbitWordParamConeSlotMixed

/-! # The finite collection of mixed plans at a retained tip slot

Use exactly the image-index set of the partial reflection expansion.
Every tip front retains the exact retarded term. The remaining slots
are indexed by their actual visible images. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {n k m l : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}

namespace CornerPlan
variable (e : Fin (k+1) → Fin n) (T : Fin (k+1) → ℝ) (X : Fin (k+1) → Plane)

def directSet := Finset.univ.filter fun i => cornerTime 0 (e i) (X (previous i)) (X i) ≠ T i

lemma mem_directSet (i : Fin (k+1)) :
    i ∈ directSet e T X ↔ cornerTime 0 (e i) (X (previous i)) (X i) ≠ T i := by
  simp [directSet]

def sheets := Fintype.piFinset (Beam.labels (beams e T X) (directSet e T X))

def plan {a : Fin (k+1) → Beam.Image} (ha : a ∈ sheets e T X) : CornerPlan e T X where
  cuts := (directSet e T X)ᶜ
  image := a
  corner i hi := by simpa only [Finset.mem_compl,mem_directSet,not_not] using hi
  direct i hi := by
    have hh : i ∈ directSet e T X := by simpa only [Finset.mem_compl,not_not] using hi
    simpa only [Beam.labels,if_pos hh] using Fintype.mem_piFinset.mp ha i

lemma variation_or_count [NeZero m]
    {h₅ : 5 ≤ n} {S : Shear.Selection n (canonical h₅).available (Fin m)}
    {O : Fin l → Order n m (Fin m)} (I : IsolatedWindow h₅ hK S O)
    (hm : 3 ≤ m) (ht : ∀ i, 0 < T i) (hs : ∑ i, T i = ∑ j, S.length j)
    {a : Fin (k+1) → Beam.Image} (ha : a ∈ sheets e T X)
    (h : (plan e T X ha).Located K) :
    (plan e T X ha).Varies K ∨ m ≤ (directSet e T X)ᶜ.card := by
  exact or_iff_not_imp_left.mpr ((plan e T X ha).count I hm ht hs h)

end CornerPlan

namespace Mesh
variable {L r η : ℝ} {P : Subdivision hn hK L} {Y : Mesh P}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {Z : Slab} {ρ : Accuracy P}

theorem MeetsTip.plans (h₅ : 5 ≤ n) (hr : 0 < r)
    (h : Y.MeetsTip r ρ η S w) (hw : w ∈ Y.surviving r Z S)
    (hρ : ∀ e x, Reference P r S e x → ρ S e x + Y.ε ≤ P.radius) :
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    ∃ X, Reference P r S e X ∧ (CornerPlan.directSet e T X)ᶜ.Nonempty ∧
      η < ρ S e X ∧ Y.Centered S w X (ρ S e X) ∧
      ∀ a, ∀ ha : a ∈ CornerPlan.sheets e T X, (CornerPlan.plan e T X ha).Located K := by
  obtain ⟨X,hX,⟨i,hi⟩,hη,hc⟩ := h
  obtain ⟨V,hV⟩ := Y.realizes hw
  refine ⟨X,hX,⟨i,Finset.mem_compl.mpr fun h => (CornerPlan.mem_directSet _ _ _ i).mp h hi⟩,hη,
    fun x hx => Metric.mem_closedBall.mpr (hc x hx).le,?_⟩
  intro a ha
  exact CornerPlan.located_near h₅ hr hX (hρ _ _ hX) hV (hc V hV) (CornerPlan.plan _ _ _ ha)

end Mesh
end Polygon.Transfer.NormalForm.Sectors
