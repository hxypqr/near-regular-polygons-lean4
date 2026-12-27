import Polygon.OrbitRouteMovingSchwartz
import Polygon.OrbitRouteMovingSimultaneous
import Polygon.OrbitWordParamConeJetPacketFamily

/-! # Multiplication by a moving wall-even gate in a translating frame -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap

namespace Coherent.Moving

structure GateMask (C : ℕ → ℝ) where
  filter : FilterMask
  smooth : ContDiff ℝ ∞ filter.f
  bound : ∀ j x, ‖iteratedFDeriv ℝ j filter.f x‖ ≤ C j

namespace GateMask
variable {C : ℕ → ℝ} (F : GateMask C) {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1)
    (x : Plane) (g : 𝓢(Plane,ℂ)) {S : Set 𝓢(Plane,ℂ)}

include F in
lemma nonneg (j : ℕ) : 0 ≤ C j := (norm_nonneg _).trans (F.bound j 0)

def zoom (h : ℝ) (x u : Plane) := F.filter.f (x+√h • u)

lemma zoom_smooth (h : ℝ) : ContDiff ℝ ∞ (F.zoom h x) :=
  F.smooth.comp (show ContDiff ℝ ∞ (fun u : Plane => x+√h • u) by fun_prop)

include hh in
lemma zoom_bound (j : ℕ) (u : Plane) :
    ‖iteratedFDeriv ℝ j (F.zoom h x) u‖ ≤ C j * (1+‖u‖)^j := by
  unfold zoom
  rw [Annulus.norm_rescale (Real.sqrt_pos.mpr hh.1)]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (sqrt_nonneg h)
    (Real.sqrt_le_one.mpr hh.2))).trans (F.bound j _)).trans
    (le_mul_of_one_le_right (F.nonneg j) (one_le_pow₀ (by simp)))

def apply (hh : h ∈ Ioc (0:ℝ) 1) (x : Plane) (g : 𝓢(Plane,ℂ)) : 𝓢(Plane,ℂ) where
  toFun u := F.zoom h x u * g u
  smooth' := (F.zoom_smooth x h).mul g.smooth'
  decay' l k := by
    have hs : Bornology.IsVonNBounded ℂ ({g} : Set 𝓢(Plane,ℂ)) :=
      Bornology.isVonNBounded_singleton g
    obtain ⟨M,_,hM⟩ := bounded_product hs F.nonneg l k
    exact ⟨M,hM g rfl _ (F.zoom_smooth x h) (F.zoom_bound hh x)⟩

lemma apply_eq (u : Plane) : F.apply hh x g u = F.zoom h x u * g u := rfl

lemma state_eq (ξ p : Plane) :
    state (F.apply hh x g) h x ξ p = F.filter.f p * state g h x ξ p := by
  have he := (Real.sqrt_pos.mpr hh.1).ne'
  simp only [state,apply_eq,zoom,smul_inv_smul₀ he,add_sub_cancel]
  ring

theorem packet_eq (ξ : Plane) :
    packet (F.apply hh x g) hh.1 x ξ = F.filter.multiplier (packet g hh.1 x ξ) := by
  apply Lp.ext
  filter_upwards [packet_ae (F.apply hh x g) hh.1 x ξ,F.filter.clip_ae (packet g hh.1 x ξ),
    packet_ae g hh.1 x ξ] with p h₁ h₂ h₃
  exact h₁.trans ((F.state_eq hh x g ξ p).trans ((congrArg (F.filter.f p * ·) h₃.symm).trans h₂.symm))

def family (C : ℕ → ℝ) (S : Set 𝓢(Plane,ℂ)) : Set 𝓢(Plane,ℂ) :=
  {u | ∃ (F : GateMask C) (h : ℝ) (hh : h ∈ Ioc (0:ℝ) 1) (x : Plane) (g : 𝓢(Plane,ℂ)),
    g ∈ S ∧ F.apply hh x g = u}

lemma mem_family (hg : g ∈ S) : F.apply hh x g ∈ family C S :=
  ⟨F,h,hh,x,g,hg,rfl⟩

theorem family_bounded (hc : ∀ j, 0 ≤ C j) (hs : Bornology.IsVonNBounded ℂ S) :
    Bornology.IsVonNBounded ℂ (family C S) := by
  apply bounded_of_product hs hc
  rintro _ ⟨F,h,hh,x,g,hg,rfl⟩
  exact ⟨g,hg,F.zoom h x,F.zoom_smooth x h,F.zoom_bound hh x,rfl⟩

theorem family_jets (hc : ∀ j, 0 ≤ C j) (hs : Bornology.IsVonNBounded ℂ S) (d k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (F : GateMask C) {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1)
      (x : Plane) (g : 𝓢(Plane,ℂ)), g ∈ S → ∀ m, PacketJets (F.apply hh x g) m h d k M := by
  obtain ⟨M,hm,hM⟩ := bounded_packets (family_bounded hc hs) d k
  exact ⟨M,hm,fun F _ hh x g hg m => hM _ (F.mem_family hh x g hg) m _⟩

end GateMask
end Coherent.Moving

open Coherent.Moving
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {A : Layout n}

theorem EvenFamily.gates (G : EvenFamily hn hR A) (hs : A.Smooth) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ᶠ z in 𝓝 (0:OrbitMark.space n),
      ∀ i, ∃ F : GateMask C, F.filter = G.m z i := by
  obtain ⟨C,hc,he⟩ := G.gate_bound hs
  refine ⟨C,hc,?_⟩
  filter_upwards [he] with z hz i
  exact ⟨⟨G.m z i,G.smooth_mask z i,fun j => hz j i⟩,rfl⟩

end Polygon.Transfer.NormalForm.Sectors

