import Polygon.OrbitHexWindowExactStability

/-! # Moving evaluation sites at the sharp allowable scale

The model has size h^(1/2). A displacement of order h^(1/4), including
retiming along the curve, therefore contributes only at order h^(3/4).
The deformation parameter is uniform on the whole comparison interval. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {l : Fin (S.degree+1) → Beam.Image}
    {x : space 6} {k : ℕ}

variable {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {E : Finset (Fin (P.n+1))}

theorem hexDensity_bound (j : Fin 12) (C : Cutoff) (i : Fin 48) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : space 6) (h : ℝ), 0 < h → ∀ s : ℝ,
      ‖hexDensity j C x i h s‖ ≤ B * h^((1:ℝ)/2) := by
  let M := Hexagon.Physical.family (trials_pos j)
  let D := M.circuits i
  let a := ∫ p, |C.band.weight p|
  have ha : 0 ≤ a := integral_nonneg (fun _ => abs_nonneg _)
  have hb (v : ℝ) : ‖profile C v‖ ≤ a := by
    have he := norm_integral_le_integral_norm (μ:=volume) (fun p => C.band.weight p • Hexagon.Packet.phase (p*v))
    simpa only [Hexagon.Packet.profile,norm_smul,Real.norm_eq_abs,norm_phase,mul_one,a] using he
  refine ⟨(2*π)^((1:ℝ)/2) * (|D.W| * a),by positivity,?_⟩
  intro x h hh s
  let v := flightShift D M.L h (s • x)
  change ‖stationaryTerm 2 h (D.W • profile C v)‖ ≤ _
  rw [stationaryTerm,norm_smul,Real.norm_eq_abs,abs_of_pos (amplitude_pos _ hh),
    norm_mul,norm_phase,one_mul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb v) (abs_nonneg _))
    (amplitude_pos 2 hh).le).trans_eq ?_
  rw [amplitude,show ((2:ℕ):ℝ) + 1 = 3 by norm_num,
    show (3:ℝ)/2-1 = 1/2 by norm_num,Real.mul_rpow (by positivity) hh.le]
  ring

namespace HexSamples
variable {A : HexSamples P r F} {hE : Isolated E} {i : Fin 48}
    {w : Y.SlotWord (F E)}
    {V : ℝ → ℝ → ℝ → Fin ((F E).degree+1) → Plane}

def Moving (A : HexSamples P r F) (hE : Isolated E) (i : Fin 48)
    (V : ℝ → ℝ → ℝ → Fin ((F E).degree+1) → Plane) :=
  let L := baseLength (trials j)
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
    ContinuousOn (V h s) (Icc 0 L) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 L), ∃ u : ℝ,
      dist (V h s t) (A.sites hE i u) + dist u t ≤ min 1 (M * h^((1:ℝ)/4))

def movedMass (Y : Mesh P) (r : ℝ) (w : Y.SlotWord (F E))
    (V : ℝ → ℝ → ℝ → Fin ((F E).degree+1) → Plane) (h s : ℝ) :=
  ∫ t in Icc 0 (baseLength (trials j)), Y.baseWeight r (V h s t) w

theorem Moving.mass (hP : P.t < 1) (hV : A.Moving hE i V) (Y : Mesh P) (w : Y.SlotWord (F E)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      |movedMass (F:=F) (E:=E) Y r w V h s - A.mass Y E w i| ≤ B * h^((1:ℝ)/4) := by
  let L := baseLength (trials j)
  have hL : 0 < L := (A.physical i).chain.pos
  obtain ⟨B,hB,hb⟩ := A.perturbation hE Y w i
  obtain ⟨M,hM,hm⟩ := hV
  refine ⟨L * (B*M),by positivity,?_⟩
  filter_upwards [hm] with h hh s hs
  obtain ⟨hc,he⟩ := hh s hs
  have hu : IntegrableOn (fun t => Y.baseWeight r (V h s t) w) (Icc 0 L) :=
    ((Y.baseWeight_smooth r w).continuous.comp_continuousOn hc).integrableOn_Icc
  have ht : IntegrableOn (A.weights Y E w i) (Icc 0 L) :=
    (A.weights_continuous hP).continuousOn.integrableOn_Icc
  rw [movedMass,HexSamples.mass,←integral_sub hu ht,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (s:=Icc 0 L) (C:=B * (M*h^((1:ℝ)/4))) measure_Icc_lt_top.ne) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc,he] with t ht hu
    obtain ⟨u,hu⟩ := hu
    rw [Real.norm_eq_abs]
    exact (hb t ht u _ (le_min_iff.mp hu).1).trans
      (mul_le_mul_of_nonneg_left (le_min_iff.mp hu).2 hB)
  rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero,smul_eq_mul]
  ring

theorem Moving.rate (hP : P.t < 1) (hV : A.Moving hE i V)
    (Y : Mesh P) (w : Y.SlotWord (F E)) (C : Cutoff) (x : space 6) :
    Rate (target 3) (fun h s =>
      movedMass (F:=F) (E:=E) Y r w V h s • hexDensity j C x i h s -
        A.mass Y E w i • hexDensity j C x i h s) := by
  obtain ⟨B,hB,hb⟩ := hV.mass hP Y w
  obtain ⟨D,hD,hd⟩ := hexDensity_bound j C i
  refine ⟨B*D,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with h hh (hp : 0 < h) s hs
  rw [←sub_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul (hh s hs) (hd x h hp s) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show target 3 = (1:ℝ)/4 + 1/2 by norm_num [target],Real.rpow_add hp]
  ring

end HexSamples
end Polygon.Transfer.NormalForm.Sectors

end
/-! # Continuous first variations of the actual sample sites

Both the spatial displacement and the retiming may vary along the orbit.
The estimates remain uniform in the marked deformation parameter. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {l : Fin (S.degree+1) → Beam.Image}
    {x : space 6} {k : ℕ}

variable {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)} {E : Finset (Fin (P.n+1))}

namespace HexSamples
variable (A : HexSamples P r F) (hE : Isolated E) (i : Fin 48)

def shifted (τ : ℝ → ℝ) (v : ℝ → Fin ((F E).degree+1) → Plane)
    (h s t : ℝ) := A.sites hE i (t + h*s*τ t) + (h*s) • v t

theorem shifted_moving {τ : ℝ → ℝ} {v : ℝ → Fin ((F E).degree+1) → Plane}
    (hτ : ContinuousOn τ (Icc 0 (baseLength (trials j))))
    (hv : ContinuousOn v (Icc 0 (baseLength (trials j)))) :
    A.Moving hE i (A.shifted hE i τ v) := by
  let L := baseLength (trials j)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=0) (b:=L)).exists_bound_of_continuousOn
    (hv.norm.add hτ.norm)
  let M := |B|
  have hp : 0 ≤ M := abs_nonneg B
  have hb (t) (ht : t ∈ Icc 0 L) : ‖v t‖ + |τ t| ≤ M := by
    have hu := hB t ht
    simp only [Pi.add_apply,Real.norm_eq_abs] at hu
    exact (le_abs_self _).trans (hu.trans (le_abs_self _))
  have he : ∀ᶠ h : ℝ in 𝓝 0, M*h < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by simp))
  have hc : Continuous (A.sites hE i) :=
    (show LipschitzWith 1 (A.sites hE i) from LipschitzWith.of_dist_le_mul fun s t => by
      simpa using A.sites_nonexpanding hE i s t).continuous
  refine ⟨M,hp,?_⟩
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with h (hh : 0 < h) h₁ hu s hs
  refine ⟨(hc.comp_continuousOn (continuousOn_id.add
    (continuousOn_const.mul hτ))).add (hv.const_smul (h*s)),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine ⟨t + h*s*τ t,?_⟩
  have has : 0 ≤ h*s := mul_nonneg hh.le hs.1
  have hg : h ≤ h^((1:ℝ)/4) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh hu.le
      (show (1:ℝ)/4 ≤ 1 by norm_num)
  rw [shifted,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg has,
    Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg has,←mul_add]
  exact (mul_le_mul (mul_le_of_le_one_right hh.le hs.2) (hb t ht)
    (by positivity) hh.le).trans ((mul_comm h M).le.trans
      (le_min h₁.le (mul_le_mul_of_nonneg_left hg hp)))

theorem shifted_rate (hP : P.t < 1) (Y : Mesh P) (w : Y.SlotWord (F E))
    (C : Cutoff) (x : space 6) {τ : ℝ → ℝ} {v : ℝ → Fin ((F E).degree+1) → Plane}
    (hτ : ContinuousOn τ (Icc 0 (baseLength (trials j))))
    (hv : ContinuousOn v (Icc 0 (baseLength (trials j)))) :
    Rate (target 3) (fun h s =>
      movedMass (F:=F) (E:=E) Y r w (A.shifted hE i τ v) h s • hexDensity j C x i h s -
        A.mass Y E w i • hexDensity j C x i h s) :=
  (A.shifted_moving hE i hτ hv).rate hP Y w C x

end HexSamples

theorem HexModels.BlockRates.of_moving {H : HexModels Y r Z σ η U}
    {A : HexSamples P r F} {hc : Away C} (hP : P.t < 1)
    (he : ∀ E, ∀ hE : Isolated E, ∀ (w : Y.SlotWord (F E)) (i : Fin 48),
      (H.matching (F E) w i).Nonempty ∨ A.Passage Y E w i →
      ∃ V, A.Moving hE i V ∧ Rate (target 3) (fun h s =>
        H.block (F E) w i hc D x k h s -
          HexSamples.movedMass (F:=F) (E:=E) Y r w V h s • hexDensity j C x i h s)) :
    H.BlockRates A hc D x k := by
  intro E hE w i hi
  obtain ⟨V,hV,hb⟩ := he E hE w i hi
  simpa only [sub_add_sub_cancel] using hb.add (hV.rate hP Y w C x)

end Polygon.Transfer.NormalForm.Sectors

