import Polygon.OrbitWordParamConePrincipalActual

/-! # Time and frequency average of a critical physical kernel product -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors Slab
variable {n m : ℕ} [NeZero n] {D : Circuit n (m+1)} {R : Body}
variable {C : Cutoff} {x : space n} {s : Arms m} {Y : Plan D C x} {L : ℝ}

structure TestPatch (Y : Plan D C x) (s : Arms m) (W : Fin (m+1) → Slab.Local)
    (b : V m → ℂ) (h t p A B E : ℝ) (v : ℂ) where
  F : Anchored D (h • t • x) s p
  a : V m → ℂ
  unit : a 0 = 1
  integrable : IntegrableOn a (F.g '' F.U)
  bound : (∫ u in F.g '' F.U, ‖a u‖) ≤ E
  small : ∀ u, a u ≠ 0 → b u ≠ 0
  derivatives : Y.Smooth (h:=h) (t:=t) (s:=s) (p:=p) F a A B
  value : v = C.chi (m+1) p • actualIntegral D W (h • t • x) F a h

def Tested (Y : Plan D C x) (s : Arms m) (W : Fin (m+1) → Slab.Local)
    (b : V m → ℂ) (L : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ A B E : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
    Admissible L (F h t) ∧ ∀ u ∈ Icc (0:ℝ) L, ∀ p,
      (C.band.weight p = 0 ∧ F h t u p = 0) ∨
      (C.band.weight p ≠ 0 ∧ Nonempty (TestPatch Y s W b h t p A B E (F h t u p)))

theorem Plan.Matched.average_rate (H : Y.Matched) (hn : 5 ≤ n)
    (hR : Regular n R) (hd : inward D) (hs : Y.supports s)
    (hc : Away C) (hL : totalLength D.legs 0 = L) (hpos : 0 < L)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (W : Fin (m+1) → Slab.Local) (b : V m → ℂ),
      (∀ i, duration D s i - ρ < (W i).W.lo ∧ (W i).W.hi < duration D s i + ρ) ∧
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ᶠ u in 𝓝 0, b u = 1) ∧
      ∀ F, Tested Y s W b L F →
        Rate (((m:ℝ)+1)/2-1/2) (fun h t =>
          average L (F h t) - contribution C L D h (t • x)) := by
  obtain ⟨W,b,hW,hb,hk,hb₀,he⟩ := H.principal hn hR hd hs hc hL hρ
  refine ⟨W,b,hW,hb,hk,hb₀,fun F hf => ?_⟩
  obtain ⟨A,B,E,hf⟩ := hf
  obtain ⟨M,hM⟩ := he A B E
  refine ⟨L * (∫ p, |C.chi (m+1) p|) * M,?_⟩
  filter_upwards [hM,hf] with h hm hh t ht
  obtain ⟨ha,hf⟩ := hh t ht
  refine (average_error (C:=C) (M:=M*h^(((m:ℝ)+1)/2-1/2)) hpos ha ?_).trans ?_
  · intro u hu p
    rcases hf u hu p with ⟨hp,hz⟩|⟨hp,⟨P⟩⟩
    · simp [hz,leadingDensity,hp,Cutoff.chi,stationaryTerm]
    rw [P.value]
    exact hm t ht p hp P.F P.a P.unit P.integrable P.bound P.small P.derivatives
  exact le_of_eq (by ring)


end Polygon.Transfer.NormalForm.Cone
