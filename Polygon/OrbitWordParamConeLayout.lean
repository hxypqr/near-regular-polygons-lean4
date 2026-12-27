import Polygon.OrbitWordParamConeStable
import Polygon.OrbitWordParamConeGeometry
import Polygon.OrbitWordParamCosWindows
import Polygon.OrbitHexWavePatchHalf

/-! # Fixed sectors and simultaneous comparison of their band-limited half waves -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Charts

variable {N : ℕ} [NeZero N]

structure Layout (N : ℕ) where
  count : ℕ
  c : Fin count → Plane
  m : Fin count → FilterMask
  edge : Fin count → Fin N

def Layout.Valid (A : Layout N) (K : Body) (v : Fin N → Plane) (ρ : ℝ) : Prop :=
  (∀ i, (A.m i).InBall (A.c i) ρ) ∧
  (∀ p ∈ interior K.pts, ∑ i, (A.m i).f p = 1) ∧
  ∀ i, ∃ Q : Body, Q.pts = corner v (A.edge i) (A.c i) (3*ρ) ∧
    Agreement K Q (A.c i) (3*ρ)

theorem fixed (hN : 5 ≤ N) {R : Body} (hn : 3 ≤ N) (hR : Regular N R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Layout N, ∀ᶠ p in 𝓝 (0 : space N),
      A.Valid (body hn hR p) (displaced p) ρ := by
  obtain ⟨d,hd,hs⟩ := separated_uniform hn
  let ρ := d/4
  have hρ : 0 < ρ := by unfold ρ;positivity
  obtain ⟨n,c,m,hc,hm,ht⟩ := masks hn hR hρ
  choose e he using fun i => fixed_side hN hn hR (hc i) (r:=3*ρ) (d:=d)
    (by positivity) (by unfold ρ;linarith) hs.self_of_nhds
  refine ⟨ρ,hρ,⟨n,c,m,e⟩,?_⟩
  filter_upwards [ht,eventually_all.mpr he] with p hp hq using ⟨hm,hp,hq⟩

theorem moving_layout (hN : 5 ≤ N) {B : Body} (hn : 3 ≤ N) (hR : Regular N B) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Layout N, ∀ x : space N,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
        A.Valid (domain hn hR x h s) (displaced (h • s • x)) ρ := by
  obtain ⟨ρ,hρ,A,hu⟩ := fixed hN hn hR
  exact ⟨ρ,hρ,A,fun x => Cone.along_arc x hu⟩

def Layout.half (A : Layout N) (Q : Fin A.count → Body) (C : Cutoff)
    (h t : ℝ) : Operators Ambient :=
  ∑ i, padded (Q i) (nested (Q i) C h t) * (A.m i).multiplier

theorem Layout.rapid (A : Layout N) {C : Cutoff} (hc : Away C) {ρ : ℝ} (hρ : 0 < ρ)
    (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (v : Fin N → Plane), A.Valid K v ρ →
      ∃ Q : Fin A.count → Body, (∀ i, (Q i).pts = corner v (A.edge i) (A.c i) (3*ρ)) ∧
        ∀ h t : ℝ, 0 < h → |t| < ρ →
        ‖padded K (nested K C h t) - A.half Q C h t‖ ≤ M * h^k := by
  obtain ⟨M,hM,he⟩ := rapid_agreement hc hρ k
  refine ⟨(A.count:ℝ)*M,by positivity,?_⟩
  rintro K v ⟨hm,ht,hh⟩
  choose Q hs hg using hh
  refine ⟨Q,hs,fun h t h₀ h₁ => ?_⟩
  rw [padded_resolve A.m ht,Layout.half,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin A.count, M*h^k := Finset.sum_le_sum fun i _ =>
      he K (Q i) (A.m i) (A.c i) (3*ρ) ρ t h (hg i) (hm i) hρ (by linarith) h₀
    _ = _ := by simp [mul_assoc]

end Polygon.Transfer.NormalForm.Sectors
