import Polygon.OrbitSpatialWaveTubeSweep

/-! # Replace initial tapered launch fields by the incoming packet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {r b : ℝ} {C : Cutoff}

open OrbitMark Shear.Billiard Shear.Billiard.Angular
variable {n : ℕ} [NeZero n]

open FourierTransform

lemma wave_launch (v : Ambient) : wave 0 v = v := by
  have he : (propagator 0).clip (𝓕 v) = 𝓕 v := by
    apply Lp.ext
    filter_upwards [(propagator 0).clip_ae (𝓕 v)] with ζ hζ
    rw [hζ]
    simp [propagator,Hexagon.Packet.phase]
  rw [wave,he,fourierInv_fourier_eq]

theorem tube_launch (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let W := tube x ξ (b*h^angleExponent m) (by positivity)
      let d := seed hr g hh x ξ
      ∀ (K : Body) (z : space n) (c : List (Fin n)) (j : Option (Fin n)),
      ‖view K z c j (W.position d 0) - view K z c j (packet g hh x ξ)‖ ≤ C*h^q := by
  obtain ⟨M,hM,hm⟩ := tube_position hr R 0 g m hb q
  refine ⟨2*M,by positivity,?_⟩
  filter_upwards [hm] with h he hh x ξ hξ W d K z c j
  have hp := he hh x ξ hξ 0 (by simp)
  rw [wave_launch] at hp
  rw [view,view,←smul_sub,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    ←map_sub,←map_sub,mul_assoc]
  refine (fold_bound _ _ _ _).trans ?_
  rw [Region.norm_pull]
  exact mul_le_mul_of_nonneg_left hp (by norm_num)

set_option maxHeartbeats 600000 in
theorem band_packet_gap (hr : 0 < r) (hc : Away C) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q B : ℝ) :
    ∃ (S : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ S ∧ 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ t : ℝ, |t| ≤ T → ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let W := tube x ξ (b*h^angleExponent m) (by positivity)
      let d := bandSeed hr hc g hh x ξ
      let f := W.position (seed hr g hh x ξ) 0
      ∀ {z : space n} {K : Body} {c w : List (Fin n)} {p u y v : Plane},
      Lift z K x ξ c p u → PhysicalSweep z K p u t w y v →
      ∃ (β : ℂ) (G : 𝓢(Plane,ℂ)), ‖β‖ = 1 ∧ G ∈ S ∧
        ∀ (i j : Option (Fin n)) (A : Ambient →L[ℂ] Ambient), ‖A‖ ≤ B →
        ‖β • fold (room K) z j (packet G hh y (‖ξ‖ • v)) -
          A (view K z c i (packet g hh x ξ))‖ ≤
        ‖view K z (c++w) j (W.position d t) - A (view K z c i f)‖ + M*h^q := by
  obtain ⟨M,hM,hm⟩ := tube_launch (n:=n) hr R g m hb q
  obtain ⟨N,hN,hn⟩ := band_sweep_view (n:=n) hr hc R T g m hb q
  have hs := turn_bounded (filtered_bounded hr (scaleBound R T) hc g)
  refine ⟨_,N + |B| * M,hs,by positivity,?_⟩
  filter_upwards [hm,hn] with h he hu hh t ht x ξ hξ W d f z K c w p u y v J H
  obtain ⟨a,_,_,_,hv⟩ := hu hh t ht x ξ hξ
  let e := Shear.Path.iso z (c++w)
  let β := (-1:ℂ)^(c++w).length * (Hexagon.Packet.phase (-t*‖ξ‖/h) * offset e h ξ)
  let G := rotate e (a.filtered hr hc g)
  obtain ⟨hβ,hg⟩ := hv J H
  refine ⟨β,G,hβ,mem_iUnion.mpr ⟨e.toRealLinearIsometryEquiv,_,⟨a,rfl⟩,rfl⟩,?_⟩
  intro i j A hA
  have hp : ‖A (view K z c i f) - A (view K z c i (packet g hh x ξ))‖ ≤ |B| * (M*h^q) := by
    rw [←map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul (hA.trans (le_abs_self _))
      (he hh x ξ hξ K z c i) (norm_nonneg _) (abs_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (view K z (c++w) j (W.position d t)) _).trans ?_
  rw [norm_sub_rev (β • _)]
  refine (add_le_add (hg j) ((norm_sub_le_norm_sub_add_norm_sub _
    (A (view K z c i f)) _).trans (add_le_add le_rfl hp))).trans_eq ?_
  ring


end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

