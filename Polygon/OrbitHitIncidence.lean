import Polygon.OrbitHitAvoid
import Polygon.OrbitUniqueMatch

/-! # A complete repeated traversal is a rotation of one marked cycle -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Coherent.Moving
open Mesh CornerPlan Stage Unfold CutOrder CornerCutoff
open scoped Classical ContDiff Fin.CommRing
set_option maxHeartbeats 760000
variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {E : Finset (Fin (P.n+1))}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {e : Fin (S.degree+1) → Fin n} {l : Fin (S.degree+1) → Beam.Image}
    {ℓ η : ℝ} {ρ : Accuracy P} {A : Stage.Spot Y Z ℓ η ρ S w}
    {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}

namespace Hit

variable [Fact (0 < B.L)] {σ d : ℝ} {f : Fin k → ℝ → Plane}
    {E₁ : Finset (Fin (Q.n+1))} {S₁ : Window.Schedule (Q.n+1)}
    (H : Synced E₁ S₁) {F : ℝ → Fin (S₁.degree+1) → Plane}
    {same : Fin k → Fin k → Prop}

def ReadsAt (Q : Subdivision hn hR B.L) {E : Finset (Fin (Q.n+1))}
    {S : Window.Schedule (Q.n+1)} (H : Synced E S)
    (F : ℝ → Fin (S.degree+1) → Plane) (d : ℝ)
    (g : ℝ → Plane) (x : AddCircle B.L) :=
  ∀ b : ℝ, |b| ≤ d → (∀ j, curve B.L g (x + ↑b + offset Q H j) ∈ interior R.pts) →
    ∀ j, curve B.L g (x + ↑b + offset Q H j) = F b j

theorem agree (p : ∀ i, FamilyCurve.Follows σ R (B.circuits i) B.L (f i))
    (hs : Separates Q (fun i => curve B.L (f i))) (hd : 0 < d) (hl : 2*d < B.L)
    {i j : Fin k} {x y : AddCircle B.L}
    (hf : ReadsAt (B:=B) Q H F d (f i) x) (hg : ReadsAt (B:=B) Q H F d (f j) y) :
    ∀ t, curve B.L (f i) (x+t) = curve B.L (f j) (y+t) := by
  obtain ⟨b,hb,he⟩ := pick hd (by linarith : d < B.L)
    ((avoid (P:=Q) (p i) H x).union (avoid (P:=Q) (p j) H y))
  have hi := hf b hb (by_contra fun hn => he (.inl hn))
  have hj := hg b hb (by_contra fun hn => he (.inr hn))
  have ha := hs H i j (x+↑b) (y+↑b) (fun l => (hi l).trans (hj l).symm)
  intro t
  simpa only [add_assoc,add_neg_cancel_left] using ha (-↑b+t)

theorem incidence (p : ∀ i, FamilyCurve.Follows σ R (B.circuits i) B.L (f i))
    (hs : Separates Q (fun i => curve B.L (f i))) (hr : Rigid B same)
    (hd : 0 < d) (hl : 2*d < B.L) (W : Fin k → ℝ → ℝ)
    (hc : ∀ j, ContinuousOn (W j) (Icc 0 B.L))
    (hw : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 B.L), W j t ≠ 0 →
      ∃ a : ℝ, |a| ≤ d ∧ ReadsAt (B:=B) Q H F d (f j) (↑t - ↑a))
    (hv : ∀ (j : Fin k) (y : AddCircle B.L),
      (∀ b : ℝ, |b| ≤ d → ∀ l, curve B.L (f j) (y+↑b+offset Q H l) = F b l) →
      ∃ t ∈ Icc 0 B.L, W j t ≠ 0)
    (i : Fin k) (x : AddCircle B.L)
    (hx : ∀ b : ℝ, |b| ≤ d → ∀ l, curve B.L (f i) (x+↑b+offset Q H l) = F b l) :
    (∀ j, same i j → Registry.Cluster B.L d (W j)) ∧
      ∀ j, ¬ same i j → ∀ᵐ t ∂volume.restrict (Icc 0 B.L), W j t = 0 := by
  constructor
  · intro j hij
    obtain ⟨y,hy⟩ := hr.move hn hR p x hij
    obtain ⟨u,hu,hw'⟩ := hv j y (by
      intro b hb l
      rw [add_assoc]
      exact (hy _).symm.trans (by rw [←add_assoc]; exact hx b hb l))
    have hf := (frequent_nonzero B.pos hu (hc j) hw').and_eventually
      ((ae_restrict_mem measurableSet_Icc).and (hw j))
    refine hf.mono ?_
    rintro t ⟨h,ht,h₁⟩
    obtain ⟨a,ha,h₂⟩ := h₁ h
    refine ⟨h,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc,hw j] with s h₃ h₄ h₅
    obtain ⟨b,hb,h₆⟩ := h₄ h₅
    have he := hr.primitive hn hR p (agree H p hs hd hl h₂ h₆)
    have h₀ : |b-a| ≤ 2*d := by
      rw [abs_le] at ha hb ⊢
      constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
    refine ⟨b-a,h₀,wrap_of_eq ht h₃ (h₀.trans_lt hl) ?_⟩
    rw [AddCircle.coe_sub,←sub_add_cancel (s : AddCircle B.L) (b:AddCircle B.L),←he]
    abel
  intro j hij
  filter_upwards [hw j] with t h
  by_contra h₀
  obtain ⟨a,_,ha⟩ := h h₀
  exact hij (hr.related hn hR p (agree H p hs hd hl
    (i:=i) (x:=x) (fun b hb _ => hx b hb) ha))

end Hit
end Polygon.Transfer.NormalForm.Sectors
