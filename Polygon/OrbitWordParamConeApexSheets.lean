import Polygon.OrbitWordParamConeApexRegion

/-! # All aperture and spatial parameters have fixed neighborhoods at zero radius -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Sector
namespace Slab
variable {δ : ℝ} {x y : Plane}

theorem apex_sheets (hd : δ ∈ Ioo (0:ℝ) π) (hz : x = 0 ∨ y = 0) (ht : ‖x‖+‖y‖ ≠ T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Bool → Set Rays,
      (∀ e, U e ∈ 𝓝 (physicalRays δ x y e)) ∧
      (∀ᶠ a : ℝ × Plane × Plane in 𝓝 (δ,x,y), ∀ e, physicalRays a.1 a.2.1 a.2.2 e ∈ U e) ∧
      ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ → W.Rapid U := by
  rcases lt_or_gt_of_ne ht with ht|ht
  · obtain ⟨b,hb,hT⟩ := exists_between ht
    let a := (π-δ)/2
    have ha : 0 < a := half_pos (sub_pos.mpr hd.2)
    have ha' : a < π-δ := half_lt_self (sub_pos.mpr hd.2)
    have hm : ‖x‖ * ‖y‖ < 1 := by rcases hz with rfl|rfl <;> simp
    refine ⟨T-b,sub_pos.mpr hT,fun _ => Apex.region a b,?_,?_,fun W hl _ =>
      Apex.uniform_rapid W ha ((add_nonneg (norm_nonneg x) (norm_nonneg y)).trans hb.le)
        (by linarith)⟩
    · intro e
      have ho : IsOpen (Apex.region a b) := by
        unfold Apex.region
        simp only [setOf_and]
        refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_) <;> exact isOpen_lt (by fun_prop) (by fun_prop)
      exact ho.mem_nhds ⟨ha',hb,hm⟩
    · have ho : IsOpen {z : Pair | a < π-z.1 ∧ ‖z.2.1‖+‖z.2.2‖ < b ∧ ‖z.2.1‖*‖z.2.2‖ < 1} := by
        simp only [setOf_and]
        refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_) <;> exact isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [ho.mem_nhds (x:=(δ,x,y)) ⟨ha',hb,hm⟩] with z hz e using hz
  have he : T < |‖x‖-‖y‖| := by
    rcases hz with rfl|rfl <;> simpa using ht
  obtain ⟨b,hb,hT⟩ := exists_between he
  let U := {z : Rays | b < |z.2.1-z.2.2|}
  refine ⟨b-T,sub_pos.mpr hb,fun _ => U,?_,?_,fun W _ hh j => ?_⟩
  · intro e
    have ho : IsOpen U := isOpen_lt continuous_const (by fun_prop)
    exact ho.mem_nhds hT
  · have ho : IsOpen {z : Pair | b < |‖z.2.1‖-‖z.2.2‖|} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds (x:=(δ,x,y)) hT] with z hz e using hz
  · refine ⟨0,le_rfl,fun δ hd x y hv h p t => ?_⟩
    have h₁ : b < |‖x‖-‖y‖| := hv false
    have h₂ : W.hi ≤ dist x y := le_trans (by linarith : W.hi ≤ |‖x‖-‖y‖|)
      (by simpa only [dist_eq_norm] using abs_norm_sub_norm_le x y)
    simp [exact_zero W hd h₂]

theorem all_sheets (hd : δ ∈ Ioo (0:ℝ) π) (ht : ∀ e, Avoids (physicalRays δ x y e) T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Bool → Set Rays,
      (∀ e, U e ∈ 𝓝 (physicalRays δ x y e)) ∧
      (∀ᶠ a : ℝ × Plane × Plane in 𝓝 (δ,x,y), ∀ e, physicalRays a.1 a.2.1 a.2.2 e ∈ U e) ∧
      ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ → W.Rapid U := by
  by_cases hz : x = 0 ∨ y = 0
  · exact apex_sheets hd hz (ht false).1
  obtain ⟨hx,hy⟩ := not_or.mp hz
  obtain ⟨ρ,hρ,U,hU,h⟩ := grazing_sheets (x:=physicalRays δ x y)
    (fun _ => sub_pos.mpr hd.2) (fun _ => sub_lt_self π hd.1)
    (fun _ => norm_pos_iff.mpr hx) (fun _ => norm_pos_iff.mpr hy) ht
  exact ⟨ρ,hρ,U,hU,eventually_all.mpr (fun e => (rays_cont e hx hy δ).tendsto (hU e)),h⟩

end Slab


end Polygon.Transfer.NormalForm.Cone
