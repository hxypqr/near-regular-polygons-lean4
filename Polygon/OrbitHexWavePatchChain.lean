import Polygon.OrbitHexWavePatchPadded
import Polygon.OrbitHexWaveCosineRoll

/-! Exact replacement of every local factor of an itinerary by the
propagator on its own comparison domain. The domains may be different
at every time and on every spatial piece. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Metric Set Tail Transfer

namespace Charts

abbrev Atlas := (a : Step) → Fin a.count → Body

variable {C D : Cutoff} {K : Body} {δ : ℝ} {Q : Atlas}

def Fits (K : Body) (Q : Atlas) (δ : ℝ) (a : Step) (i : Fin a.count) : Prop :=
  Q a i = K ∨ ∃ c : Plane, ∃ R r : ℝ, Agreement K (Q a i) c R ∧ (a.cuts.mask i).InBall c r ∧
    0 < r ∧ r+(|a.dt|+δ) ≤ R

def Matches (K : Body) (Q : Atlas) (δ : ℝ) : (l : List Step) → Paths l → Prop
  | [],_ => True
  | a :: l,(i,p) => Fits K Q δ a i ∧ Matches K Q δ l p

def compose (Q : Atlas) (hd : Away D) (h δ : ℝ) :
    (l : List Step) → Paths l → Operators Ambient
  | [],_ => 1
  | a :: l,(i,p) =>
    (padded (Q a i) (travel (Q a i) hd h δ a.dt) * (a.cuts.mask i).multiplier) *
      compose Q hd h δ l p

theorem replace (hd : Away D) (h : ℝ) (hd' : 0 < δ) (l : List Step) (p : Paths l)
    (hp : Matches K Q δ l p) (v : Mass K) :
    compose Q hd h δ l p v.val = (sliced K (travel K hd h δ) l p v).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Fin a.count × Paths l at p
    obtain ⟨i,p⟩ := p
    change Fits K Q δ a i ∧ Matches K Q δ l p at hp
    obtain ⟨ha,hp⟩ := hp
    have he : padded K (travel K hd h δ a.dt) * (a.cuts.mask i).multiplier =
        padded (Q a i) (travel (Q a i) hd h δ a.dt) * (a.cuts.mask i).multiplier := by
      rcases ha with he|⟨c,R,r,g,hm,hr,ht⟩
      · rw [he]
      exact g.padded_local hm hr hd' ht hd h
    rw [compose,← he]
    change (padded K (travel K hd h δ a.dt) * (a.cuts.mask i).multiplier)
      (compose Q hd h δ l p v.val) = _
    rw [ih p hp]
    rfl

def restrictTo (K : Body) (T : Operators Ambient) : Operators (Mass K) :=
  (closed K).orthogonalProjectionOnto.comp (T.comp (closed K).subtypeL)

theorem sliced_eq (hd : Away D) (h : ℝ) (hd' : 0 < δ) (l : List Step) (p : Paths l)
    (hp : Matches K Q δ l p) :
    sliced K (travel K hd h δ) l p = restrictTo K (compose Q hd h δ l p) := by
  ext1 v
  change _ = (closed K).orthogonalProjectionOnto (compose Q hd h δ l p v.val)
  rw [replace hd h hd' l p hp]
  exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

theorem word_eq (C : Cutoff) (hd : Away D) (h : ℝ) (hd' : 0 < δ)
    (l : List Step) (p : Paths l) (hp : Matches K Q δ l p) :
    localWord K C hd h δ l p = bandTrace K C h (restrictTo K (compose Q hd h δ l p)) := by
  rw [localWord,sliced_eq hd h hd' l p hp]

end Charts
end Polygon.Hexagon.Packet.Spectral
