import Polygon.OrbitSpatialFamilyGate
import Polygon.OrbitSpatialFinite

/-! # Bounded-family screened propagation along the actual near-regular polygon arc -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap

set_option maxHeartbeats 1000000 in
theorem mobile_screen_family (h₅ : 5 ≤ N) (F : Mobile Y Z) (X : space N) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (i : Fin (S.degree+1))
    {r σ B : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hB : σ ≤ B)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := elapsed P S i
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ g ∈ V, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∃ hF : F.Ready z,
      ∀ (a : Fin N) (J : ℝ), T ≤ J → ∀ x ξ : Plane,
      let γ := h^angleExponent m
      (∀ p ∈ K.pts, r ≤ dist p (point (a+1) z) →
        (angleScreen z a J γ).f p ≠ 1 → dist p x ≤ √h → ∀ κ ∈ Icc σ B,
        σ*γ*(1+‖ξ‖)/(129*(1+B)) ≤
          ‖fderiv ℝ (Angular.phase x ξ (point (a+1) z) (-κ)) p‖) ∨
      (σ/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*B ∧
      let ρ := min (r/2) 1 * γ / 64
      ∃ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y e ∧
      diskChart z K p ρ j ∧ diskChart z K y ρ l ∧
      (∀ l : List (Fin N), l.length ≤ 1 → ∀ z' : Plane, dist y z' ≤ (r/2)*γ/32 →
        ∀ j : Fin N, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*γ/32 <
          ‖fderiv ℝ (Angular.phase y (‖ξ‖ • e) (Shear.Path.iso z l (point j z)) η) z'‖) ∧
      ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ a : Fin Y.A.count, ∃ F' ∈ U,
        let u := view K z c j (Coherent.Moving.packet g hh x ξ)
        let b := β • fold (room K) z l (Coherent.Moving.packet F' hh y (‖ξ‖ • e))
        ‖((F.place z hF).A.m a).multiplier ((F.place z hF).passes Z hc hd K h S i u) - b‖ ≤ M*h^q ∧
        ‖((F.place z hF).A.m a).multiplier (ContinuousLinearMap.adjoint ((F.place z hF).passes Z hc hd K h S i)
          (mirrorWave u)) - mirrorWave b‖ ≤ M*h^q) := by
  intro T
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ := screen_paired_family F.G hz hc hd i hr hσ hB hV m q
  refine ⟨U,M,hU,hM,?_⟩
  have hN : ∀ᶠ z in 𝓝 (0:space N), z ∈ Metric.closedBall (0:space N) d :=
    Metric.closedBall_mem_nhds _ hd'
  filter_upwards [hm,along_arc X (near_tables h₅ hR),along_arc X F.ready,
      along_arc X hN] with h he ht hf hv hh g hgin τ hτ z K
  refine ⟨hf τ hτ,?_⟩
  exact he hh g hgin K z (hv τ hτ) (ht τ hτ)

set_option maxHeartbeats 1400000 in
/-- A single output family and constant work simultaneously for every
passage of every schedule of the given subdivision. The output contains the
input family, so unused passages can be skipped. -/
theorem mobile_screen_uniform (h₅ : 5 ≤ N) (F : Mobile Y Z) (X : space N) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D)
    {r σ B : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hB : σ ≤ B)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧ V ⊆ U ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∃ hF : F.Ready z,
      ∀ g ∈ V, ∀ (S : Window.Schedule (P.n+1)) (i : Fin (S.degree+1)),
      let T := elapsed P S i
      ∀ (a : Fin N) (J : ℝ), T ≤ J → ∀ x ξ : Plane,
      let γ := h^angleExponent m
      (∀ p ∈ K.pts, r ≤ dist p (point (a+1) z) →
        (angleScreen z a J γ).f p ≠ 1 → dist p x ≤ √h → ∀ κ ∈ Icc σ B,
        σ*γ*(1+‖ξ‖)/(129*(1+B)) ≤
          ‖fderiv ℝ (Angular.phase x ξ (point (a+1) z) (-κ)) p‖) ∨
      (σ/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*B ∧
      let ρ := min (r/2) 1 * γ / 64
      ∃ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y e ∧
      diskChart z K p ρ j ∧ diskChart z K y ρ l ∧
      (∀ l : List (Fin N), l.length ≤ 1 → ∀ z' : Plane, dist y z' ≤ (r/2)*γ/32 →
        ∀ j : Fin N, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*γ/32 <
          ‖fderiv ℝ (Angular.phase y (‖ξ‖ • e) (Shear.Path.iso z l (point j z)) η) z'‖) ∧
      ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ a : Fin Y.A.count, ∃ F' ∈ U,
        let u := view K z c j (Coherent.Moving.packet g hh x ξ)
        let b := β • fold (room K) z l (Coherent.Moving.packet F' hh y (‖ξ‖ • e))
        ‖((F.place z hF).A.m a).multiplier ((F.place z hF).passes Z hc hd K h S i u) - b‖ ≤ M*h^q ∧
        ‖((F.place z hF).A.m a).multiplier (ContinuousLinearMap.adjoint ((F.place z hF).passes Z hc hd K h S i)
          (mirrorWave u)) - mirrorWave b‖ ≤ M*h^q) := by
  classical
  let J := Σ S : Window.Schedule (P.n+1), Fin (S.degree+1)
  letI : Fintype J := Fintype.ofFinite _
  choose U M hU hM hm using fun j : J =>
    mobile_screen_family h₅ F X hz hc hd j.2 hr hσ hB hV m q
  refine ⟨V ∪ ⋃ j, U j, ∑ j, M j,
    hV.union (Bornology.isVonNBounded_iUnion.mpr hU),
    Finset.sum_nonneg (fun j _ => hM j),subset_union_left,?_⟩
  filter_upwards [eventually_all.mpr hm,along_arc X F.ready] with h he hf hh τ hτ z K
  refine ⟨hf τ hτ,?_⟩
  intro g hg S i T a L hL x ξ γ
  let j : J := ⟨S,i⟩
  obtain ⟨hF,hray⟩ := he j hh g hg τ hτ
  rcases hray a L hL x ξ with hs|⟨h₁,h₂,c,w,p,v,y,e,j',l,hJ,hw,hj,hl,hg',β,hβ,ha⟩
  · exact Or.inl hs
  refine Or.inr ⟨h₁,h₂,c,w,p,v,y,e,j',l,hJ,hw,hj,hl,hg',β,hβ,?_⟩
  intro b
  obtain ⟨f,hf',hp,hp'⟩ := ha b
  have hbd : M j * h^q ≤ (∑ i, M i) * h^q :=
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hM i) (Finset.mem_univ j))
      (Real.rpow_nonneg hh.le _)
  exact ⟨f,Or.inr (mem_iUnion.mpr ⟨j,hf'⟩),hp.trans hbd,hp'.trans hbd⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
