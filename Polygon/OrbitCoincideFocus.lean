import Polygon.OrbitCoincideGrid

/-! # A single sample can recognize an exact time shift locally -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

variable [Fact (0 < L)]

/-- A periodic path contains an injective open arc. -/
def Arc (f : AddCircle L → Plane) := ∃ t, ∃ U ∈ 𝓝 t, InjOn f U

variable {f g : AddCircle L → Plane}

omit [Fact (0 < L)] in
lemma focus (hf : Continuous f) (hg : Continuous g) (hi : Arc f) (x y : AddCircle L) :
    ∃ u, ∀ᶠ z : (AddCircle L × AddCircle L) × AddCircle L in 𝓝 ((x,y),u),
      f (z.1.1+z.2) = g (z.1.2+z.2) → ∀ w, f (z.1.1+w) = g (z.1.2+w) := by
  by_cases h : ∀ u, f (x+u) = g (y+u)
  · obtain ⟨t,U,hU,hI⟩ := hi
    have hh (a : AddCircle L) : f (x + (a-y)) = g a := by rw [h]; simp
    let X : (AddCircle L × AddCircle L) × AddCircle L → AddCircle L := fun z => z.1.1+z.2
    let Y : (AddCircle L × AddCircle L) × AddCircle L → AddCircle L := fun z => x + (z.1.2+z.2-y)
    let u := t-x
    have hx : X ((x,y),u) = t := by simp [X,u]
    have hy : Y ((x,y),u) = t := by simp [Y,u]
    have hc : Continuous X := by unfold X; fun_prop
    have hd : Continuous Y := by unfold Y; fun_prop
    refine ⟨u,?_⟩
    have ha : ∀ᶠ z in 𝓝 ((x,y),u), X z ∈ U := hc.continuousAt.eventually (hx.symm ▸ hU)
    have hb : ∀ᶠ z in 𝓝 ((x,y),u), Y z ∈ U := hd.continuousAt.eventually (hy.symm ▸ hU)
    filter_upwards [ha,hb] with z hz hz' he w
    have heq : X z = Y z := hI hz hz' (he.trans (hh _).symm)
    unfold X Y at heq
    rw [← hh (z.1.2+w),show z.1.1+w = x + (z.1.2+w-y) by
      calc
        _ = (z.1.1+z.2)+(w-z.2) := by abel
        _ = _ := by rw [heq]; abel]
  push Not at h
  obtain ⟨u,hu⟩ := h
  let D : (AddCircle L × AddCircle L) × AddCircle L → Plane :=
    fun z => f (z.1.1+z.2) - g (z.1.2+z.2)
  have hc : Continuous D := by unfold D; fun_prop
  have h₀ : D ((x,y),u) ≠ 0 := sub_ne_zero.mpr hu
  refine ⟨u,?_⟩
  filter_upwards [hc.continuousAt.eventually_ne h₀] with z hz he
  exact (hz (sub_eq_zero.mpr he)).elim

lemma resolve_local (hf : Continuous f) (hg : Continuous g) (hi : Arc f) (x y : AddCircle L) :
    ∃ U ∈ 𝓝 (x,y), ∃ v ∈ Icc (0:ℝ) L, ∃ d : ℝ, 0 < d ∧ ∀ z ∈ U,
      ∀ w : ℝ, |w-v| < d → f (z.1+↑w) = g (z.2+↑w) → ∀ u, f (z.1+u) = g (z.2+u) := by
  obtain ⟨u,h⟩ := focus hf hg hi x y
  rw [nhds_prod_eq] at h
  obtain ⟨A,hA,B,hB,H⟩ := eventually_prod_iff.mp h
  let v := AddCircle.equivIoc L 0 u
  have he : (v.val : AddCircle L) = u := AddCircle.coe_equivIoc
  have hcoe : Continuous (fun v : ℝ => (v : AddCircle L)) := AddCircle.continuous_mk' _
  rw [← he] at hB
  obtain ⟨d,hd,hc⟩ := Metric.eventually_nhds_iff_ball.mp (hcoe.continuousAt.eventually hB)
  have hv : v.val ∈ Icc (0:ℝ) L := ⟨v.property.1.le, by simpa using v.property.2⟩
  refine ⟨{z | A z},hA,v.val,hv,d,hd,?_⟩
  intro z hz w hw
  exact H hz (hc w (by rwa [mem_ball,Real.dist_eq]))

end Stage
end Polygon.Transfer.NormalForm.Sectors
