import Polygon.TailTrials
import Polygon.TailCore
import Polygon.TailCoercive

/-! # Dense trial reduction for affine transport
A common class of pairs may contain piecewise smooth functions.
It suffices to cover compactly supported smooth trials in each direction.
The bounds, extension, eigenvectors and complex perturbation are internal. -/
noncomputable section
namespace Polygon.Tail.Physical
open OrbitMark OrbitFactor Filter Topology
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n] {R K : Body}

def Matches (p : space n) (f g : H K × H R) : Prop :=
  energy p f.2 g.2 = ⟪g.1,f.1⟫_ℝ ∧
  mass p (embed R f.2) (embed R g.2) = ⟪embed K g.1,embed K f.1⟫_ℝ

def Covers (S : Set (H K × H R)) : Prop :=
  (∀ u, trial u → ∃ v, (u,v) ∈ S) ∧ (∀ v, trial v → ∃ u, (u,v) ∈ S)

set_option maxHeartbeats 750000 in
lemma core_of_relation {p : space n} (S : Submodule ℝ (H K × H R)) (hc : Covers (K:=K) (R:=R) {x | x ∈ S})
    (h : ∀ f ∈ S, ∀ g ∈ S, Matches p f g) : Core p R K := by
  let i : S →ₗ[ℝ] H K := (LinearMap.fst ℝ (H K) (H R)).comp S.subtype
  let j : S →ₗ[ℝ] H R := (LinearMap.snd ℝ (H K) (H R)).comp S.subtype
  refine ⟨S,inferInstance,inferInstance,i,j,trials_dense _ ?_,trials_dense _ ?_,
    fun f g => h f f.property g g.property⟩
  · intro u hu
    obtain ⟨v,hv⟩ := hc.1 u hu
    exact ⟨⟨(u,v),hv⟩,rfl⟩
  · intro v hv
    obtain ⟨u,hu⟩ := hc.2 v hv
    exact ⟨⟨(u,v),hu⟩,rfl⟩

def SmoothTransport (hn : 3 ≤ n) (hR : Regular n R) : Prop :=
  ∀ᶠ p in 𝓝 (0 : space n), ∃ S : Submodule ℝ (H (body hn hR p) × H R),
    Covers (K:=body hn hR p) (R:=R) {x | x ∈ S} ∧ ∀ f ∈ S, ∀ g ∈ S, Matches p f g

variable {hn : 3 ≤ n} {hR : Regular n R}

theorem SmoothTransport.change (h : SmoothTransport hn hR) : RealChange hn hR := by
  unfold SmoothTransport at h
  filter_upwards [h,bound (n:=n) R] with p hp hb
  obtain ⟨S,hc,hs⟩ := hp
  exact core_change p (core_of_relation S hc hs) hb

theorem SmoothTransport.contours (h : SmoothTransport hn hR) : Contours hn hR (Fan.chart n) :=
  h.change.contours

theorem SmoothTransport.estimates (h : SmoothTransport hn hR) : Estimates hn hR :=
  h.contours.disks.estimates

end Polygon.Tail.Physical
