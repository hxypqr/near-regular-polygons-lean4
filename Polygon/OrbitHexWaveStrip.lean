import Polygon.OrbitHexWaveFull
import Polygon.OrbitHexWaveRidgeBound
import Polygon.OrbitHexWavePulse

/-! Reduction of the four-bracket hypothesis to local pointwise
frequency bounds. The coordinate charts for each bracket may be
chosen independently. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real Tail Filter Topology MeasureTheory

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {h C : ℝ}

structure Bracket (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (h C : ℝ) where
  D : Operators F
  I : F →ₗᵢ[ℂ] LpSpace (volume : Measure Point)
  J : F →ₗᵢ[ℂ] LpSpace (volume : Measure Point)
  K : Point → Point → ℂ
  law : Realized I J D K
  strip : Ridge K h (h^((7:ℝ)/16)) C

def Radial.bracket {K : Point → Point → ℂ} {I J : F →ₗᵢ[ℂ] LpSpace (volume : Measure Point)}
    {D : Operators F} (P : Radial K h (h^((7:ℝ)/16)) C) (hh : 0 < h) (hc : π ≤ C)
    (hd : Realized I J D K) : Bracket F h C :=
  ⟨D,I,J,K,hd,P.ridge hh hc⟩

structure Segment (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (h C : ℝ) where
  before : Operators F
  after : Operators F
  first : Bracket F h C
  second : Bracket F h C
  hb : ‖before‖ ≤ C
  ha : ‖after‖ ≤ C

def Segment.block (P : Segment F h C) :=
  P.before * P.first.D * P.after * P.second.D

theorem Segment.package (P : Segment F h C) (b : HilbertBasis ℕ ℂ F)
    (hh : 0 < h) (hc : 0 < C) :
    ∃ Q : Pair b h (C + C^3), Q.block = P.block := by
  obtain ⟨A,hA,hB⟩ := P.second.strip.hilbert hh hc P.second.law b
  have h₁ : C ≤ C + C^3 := le_add_of_nonneg_right (by positivity)
  have h₂ : C^3 ≤ C + C^3 := le_add_of_nonneg_left hc.le
  have ho := P.first.strip.operator hh hc P.first.law
  exact ⟨⟨P.before,P.after,P.first.D,P.second.D,A,hA,P.hb.trans h₁,P.ha.trans h₁,
    ho.trans (mul_le_mul_of_nonneg_right h₂ (by positivity)),
    hB.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))⟩,rfl⟩

def LocalKernels (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (b : HilbertBasis ℕ ℂ E) (P Q : Segment E h C),
      f h s = trace b (P.block * Q.block)

theorem LocalKernels.angular {f : ℝ → ℝ → ℂ} (H : LocalKernels f) : Angular f := by
  obtain ⟨C,hc,hC⟩ := H
  refine ⟨C + C^3,?_⟩
  filter_upwards [hC,self_mem_nhdsWithin] with h he hh s hs
  obtain ⟨E,m,n,c,b,P,Q,hz⟩ := he s hs
  obtain ⟨p,hp⟩ := P.package b hh hc
  obtain ⟨q,hq⟩ := Q.package b hh hc
  exact ⟨E,m,n,c,b,p,q,by rw [hp,hq,hz]⟩

theorem LocalKernels.rate {f : ℝ → ℝ → ℂ} (H : LocalKernels f) : Rate (3/4) f :=
  H.angular.rate

end Polygon.Hexagon.Packet.Strict
