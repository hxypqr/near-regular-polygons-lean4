import Polygon.OrbitHexWavePaths
import Polygon.OrbitHexWaveLoss
import Polygon.OrbitHexGraded

/-! One estimate for the full complex trace per trial, independent of the
polynomial degree. No projection or estimates for individual jets enter
the stationary hypothesis. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology OrbitMark OrbitFactor Transfer Physical

variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C : Cutoff} {b : ℕ} {hb : 0 < b} {x : space 6}

def principalTrace (hb : 0 < b) (C : Cutoff) (h : ℝ) (y : space 6) :=
  h ^ ((1:ℝ)/2) • (prefactor (baseLength b) * paths hb C h y)

def Remainder (hn : 3 ≤ 6) (hR : Regular 6 R) (hb : 0 < b) (C : Cutoff) (x : space 6) : Prop :=
  ∃ A : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ‖raw hn hR C (baseLength b) h (s • x) - principalTrace hb C h (s • x)‖ ≤ A*h^((3:ℝ)/4)

theorem stationary (hr : Remainder hn hR hb C x) (d : ℕ) :
    Wave.Small (fun h => (family hb).bandTrace hn hR C d h ∘ Wave.line x -
      (family hb).leading C d x h) := by
  obtain ⟨A,hA⟩ := hr
  let P := projected (baseLength b) d
  refine ⟨‖P‖*A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h ha hh s hs
  change 0 < h at hh
  have he : h^(-(1:ℝ)/2) * h^((1:ℝ)/2) = 1 := by
    rw [← Real.rpow_add hh,show -(1:ℝ)/2 + 1/2 = 0 by norm_num,Real.rpow_zero]
  have hl : h^(-(1:ℝ)/2) * P (principalTrace hb C h (s • x)) =
      (family hb).leading C d x h s := by
    rw [principalTrace,map_smul,smul_eq_mul,← mul_assoc,he,one_mul]
    exact projection hb C d x h s
  change ‖C.trace hn hR 3 d (baseLength b) (Transfer.normalize 3 (baseLength b))
    (correction 3) h (s • x) - (family hb).leading C d x h s‖ ≤ _
  rw [to_trace hn hR C _ _ hh,← hl]
  change ‖h^(-(1:ℝ)/2) * P _ - h^(-(1:ℝ)/2) * P _‖ ≤ _
  rw [← mul_sub,← map_sub,norm_mul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (ha s hs) (norm_nonneg _))) (by positivity)).trans ?_
  rw [show (1:ℝ)/4 = -1/2+3/4 by norm_num,Real.rpow_add hh]
  exact le_of_eq (by ring)

structure PacketData (hn : 3 ≤ 6) (hR : Regular 6 R) (hb : 0 < b) (C : Cutoff) : Prop where
  asymptotic : ∀ x, Remainder hn hR hb C x
  smooth : ∀ x, Loss6 (fun h => raw hn hR C (baseLength b) h ∘ Wave.line x)

theorem PacketData.bounds (D : PacketData hn hR hb C) (d : ℕ) :
    (family hb).Bounds hn hR C d where
  stationary x := stationary (D.asymptotic x) d
  derivative x := derivative hb d (D.smooth x)

def Estimates (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ C : Cutoff, PacketData hn hR (trials_pos j) C

theorem Estimates.bounds (E : Estimates hn hR) : Physical.Bounds hn hR := by
  choose C hC using E
  exact ⟨fun i j => C (sample i j),fun i j => (hC _).bounds _⟩

theorem Estimates.generation {ι : Type} [Fintype ι] (E : Estimates hn hR) (A : Invariants 6 ι)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space 6 →L[ℝ] W}
    (Z : Tail.Contours hn hR J) (S : MarkedSeries hn hR) :
    Generation (S.fullRow A) 6 := Graded.generation A E.bounds Z S

end Polygon.Hexagon.Packet
