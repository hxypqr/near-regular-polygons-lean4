import Polygon.OrbitMobileMassShift

/-! # From moving weighted stationary charts to a single circuit estimate

A word with no interior passage has zero reference mass even for the
refined partition. A uniform compact family of normal amplitudes suffices
for each remaining word, with no division by any mask. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical ContDiff SchwartzMap
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (F E)} {x z : space 6} {k : ℕ}

namespace HexSamples
variable (A : HexSamples P r F) (B : Mobile Y Z)

theorem mobileMass_zero_of_no_passage {i : Fin 48} (h : ¬A.Passage Y E w i) :
    A.mobileMass B 0 E w i = 0 := by
  unfold mobileMass
  apply integral_eq_zero_of_ae
  filter_upwards [(A.physical i).open_samples P] with t ht
  change A.mobileWeights B 0 E w i t = 0
  by_cases he : Isolated E
  · rw [A.mobileWeights_eq B 0 he w i t]
    by_contra hg
    refine h ⟨he,t,ht.1,?_⟩
    change ∀ l, ¬Y.nearTip r (w l) ∧ A.sites he i t l ∈ interior R.pts ∧
      (Y.A.m (w l)).f (A.sites he i t l) ≠ 0
    intro l
    have hh : B.outside r 0 (w l) (A.sites he i t l) ≠ 0 := fun h₀ =>
      hg (Finset.prod_eq_zero (Finset.mem_univ l) h₀)
    refine ⟨fun hn' => hh (if_pos hn'),ht.2 _,?_⟩
    have hm : (B.G.m 0 (w l)).f (A.sites he i t l) ≠ 0 := by
      intro h₀
      exact hh (by simp [Mobile.outside,h₀])
    exact B.G.support.self_of_nhds (w l) (subset_tsupport _ hm)
  simp only [mobileWeights,Mobile.registered,dif_neg he]

variable {A} {hE : Isolated E} {i : Fin 48}
    {V : ℝ → ℝ → ℝ → Fin ((F E).degree+1) → Plane}
    {f : ℝ → ℝ → ℂ} {K : Set 𝓢(NormalForm.E 2, ℂ)} {M : ℝ}

theorem Moving.chart_rate (hV : A.Moving hE i V) (w : Y.SlotWord (F E))
    (hM : 0 ≤ M) (hK : IsCompact K)
    (hf : let D := Hexagon.Physical.family (trials_pos j)
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∃ G : ℝ → ℝ → ℂ,
        Admissible D.L G ∧ f h s = average D.L G ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 D.L), ∀ᵐ p : ℝ,
          (C.band.weight p = 0 ∧ G t p = 0) ∨
          Nonempty (WeightedChart (D.circuits i) C D.L h p (s • x) K M
            (B.gateProduct r (h • s • x) (V h s t) w) (G t p))) :
    Rate (target 3) (fun h s => f h s -
      A.mobileMass B 0 E w i • hexDensity j C x i h s) := by
  let D := Hexagon.Physical.family (trials_pos j)
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn
    ((major_continuous (m:=2)).comp continuous_fourierNormal).continuousOn
  have hb' : ∀ a ∈ K, major (fourierNormal a) ≤ |b| :=
    fun a ha => ((le_abs_self _).trans (hb _ ha)).trans (le_abs_self _)
  let N := (2*π)^(((2:ℝ)+1)/2-1) * (|b|+M)
  have he : Rate (target 3) (fun h s => f h s -
      travellingMass (F:=F) (E:=E) B r w V x h s • hexDensity j C x i h s) := by
    obtain ⟨_,_,hm⟩ := hV
    refine ⟨D.L * ((∫ p, |C.chi 3 p|) * N),?_⟩
    filter_upwards [hf,hm,self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
      with h ht hu (hh : 0 < h) h1 s hs
    obtain ⟨G,ha,hg,he⟩ := ht s hs
    have hi : IntegrableOn (fun t => B.gateProduct r (h • s • x) (V h s t) w) (Icc 0 D.L) :=
      ((B.gateProduct_smooth r w).continuous.comp_continuousOn
        (continuousOn_const.prodMk (hu s hs).1)).integrableOn_Icc
    rw [hg,mul_assoc,mul_assoc]
    apply weighted_image_error D.pos hi ha (D:=D.circuits i) (C:=C) (v:=flightShift (D.circuits i) D.L h (s • x))
    filter_upwards [he] with t he'
    filter_upwards [he'] with p hp
    rcases hp with ⟨hp,hz⟩ | W
    · simp [hz,leadingDensity,hp,Cutoff.chi,stationaryTerm]
    refine (W.some.bound hh h1.le (abs_nonneg b) hb').trans ?_
    unfold N
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (abs_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_ge hh h1.le (by norm_num [target])
  simpa only [sub_add_sub_cancel] using he.add (hV.travelling_rate B w C x)

end HexSamples
end Polygon.Transfer.NormalForm.Sectors
