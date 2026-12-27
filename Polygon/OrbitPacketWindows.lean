import Polygon.OrbitHexWaveSommerfeldMaskExtend
import Polygon.OrbitPacketBefore

/-! # A bounded Schwartz family for the interior angular window

A smooth continuation of the angular coordinate across the side walls
gives a global multiplier at the packet scale. The coherent envelope is
uniformly bounded in every Schwartz seminorm. On the physical annulus
the new packet agrees with the actual angular mask times the old one. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Coherent.Moving Shear.Billiard Shear.Billiard.Angular Annulus
open scoped ContDiff SchwartzMap
variable {N : ℕ} [NeZero N] {r R : ℝ}

/-- The smooth extension only changes the mask outside its physical annulus. -/
lemma screen_extension (b : BranchExtension r R) {z : space N} {K : Body}
    (G : Tail.Fan.NormalData K z) (e : Fin N) (L a : ℝ) {p : Plane}
    (hp : p ∈ interior K.pts) (hd : dist p (point (e+1) z) ∈ Icc r R) :
    b.lift z e (angleMask (bearings z e L) a) p = (angleScreen z e L a).f p := by
  have hx := (in_sector G e p).mp (interior_mono (body_sector G e) hp)
  rw [← point_lens] at hd
  have he := (b.agrees _ (cone_left hx).le hd.1 hd.2).trans (branch_eq (G.gap e) hx)
  change (angleMask (bearings z e L) a (b.f (centerFrame z e p)) : ℂ) =
    (angleMask (bearings z e L) a (Sector.azimuth (centerFrame z e p)) : ℂ)
  rw [he]

theorem screen_packet_jets (b : BranchExtension r R) (L : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : space N) (e : Fin N) (m : ℕ) (h : ℝ),
      h ∈ Ioc (0:ℝ) 1 → ∀ x y : Plane,
      ‖iteratedFDeriv ℝ j (fun u => b.lift z e
        (angleMask (bearings z e L) (h^angleExponent m)) (x+√h • u)) y‖ ≤
        C * h^((j:ℝ)/(4*((m:ℝ)+1))) := by
  obtain ⟨C,hC,hc⟩ := b.lift_bound (N:=N) (jetCost (charts N L).ncard) j
  refine ⟨C,hC,?_⟩
  intro z e m h hh x y
  have hα : 0 ≤ angleExponent m := by
    unfold angleExponent
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have ha : h ^ angleExponent m ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hh.1 _,Real.rpow_le_one hh.1.le hh.2 hα⟩
  rw [norm_rescale (Real.sqrt_pos.mpr hh.1),←packet_power hh.1 m j,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hc _ ha _ (angleMask_uniform
    (bearings_card z e L) ha.1) z e _) (by positivity)

theorem lifted_family {U : Set 𝓢(Plane,ℂ)} (hU : Bornology.IsVonNBounded ℂ U)
    {r : ℝ} (hr : 0 < r) (R L : ℝ) (m : ℕ) :
    ∃ V : Set 𝓢(Plane,ℂ), Bornology.IsVonNBounded ℂ V ∧
      ∀ (z : space N) (K : Body), Tail.Fan.NormalData K z →
      ∀ (e : Fin N) (h : ℝ) (hh : h ∈ Ioc (0:ℝ) 1) (x ξ : Plane) (g : 𝓢(Plane,ℂ)),
      g ∈ U → ∃ f ∈ V, ∀ᵐ p ∂volume, p ∈ interior K.pts →
        dist p (point (e+1) z) ∈ Icc r R →
        (Coherent.Moving.packet f hh.1 x ξ) p =
          (angleScreen z e L (h^angleExponent m)).f p * (Coherent.Moving.packet g hh.1 x ξ) p := by
  obtain ⟨b⟩ := extend_branch hr R
  choose A hA ha using screen_packet_jets (N:=N) b L
  let V : Set 𝓢(Plane,ℂ) := {f | ∃ g ∈ U, ∃ u : Plane → ℂ, ContDiff ℝ ∞ u ∧
    (∀ j y, ‖iteratedFDeriv ℝ j u y‖ ≤ A j * (1+‖y‖)^j) ∧ ⇑f = fun y => u y * g y}
  refine ⟨V,bounded_of_product hU hA (fun _ hf => hf),?_⟩
  intro z K G e h hh x ξ g hg
  let w := b.lift z e (angleMask (bearings z e L) (h^angleExponent m))
  let u := fun y : Plane => w (x+√h • y)
  have hu : ContDiff ℝ ∞ u := (b.lift_smooth z e (angleMask_smooth _ _)).comp
    (show ContDiff ℝ ∞ (fun y : Plane => x+√h • y) by fun_prop)
  have hb (j : ℕ) (y : Plane) : ‖iteratedFDeriv ℝ j u y‖ ≤ A j * (1+‖y‖)^j := by
    refine (ha j z e m h hh x y).trans (mul_le_mul_of_nonneg_left ?_ (hA j))
    exact (Real.rpow_le_one hh.1.le hh.2 (by positivity)).trans (one_le_pow₀ (by simp))
  let f : 𝓢(Plane,ℂ) := {
    toFun := fun y => u y * g y
    smooth' := hu.mul g.smooth'
    decay' := fun l k => by
      obtain ⟨M,_,hM⟩ := bounded_product hU hA l k
      exact ⟨M,hM g hg u hu hb⟩ }
  refine ⟨f,⟨g,hg,u,hu,hb,rfl⟩,?_⟩
  filter_upwards [packet_ae f hh.1 x ξ,packet_ae g hh.1 x ξ] with p hf hg' hp hd
  have he : w p = (angleScreen z e L (h^angleExponent m)).f p :=
    screen_extension b G e L _ hp hd
  rw [hf,hg',←he]
  have hf' (y : Plane) : f y = w (x+√h • y) * g y := rfl
  simp only [state,hf',smul_inv_smul₀ (Real.sqrt_pos.mpr hh.1).ne',add_sub_cancel]
  ring

end Polygon.Transfer.NormalForm.Sectors.Mesh
