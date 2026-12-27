import Polygon.OrbitRouteUniform
import Polygon.OrbitWordParamConeLineTimes

/-! # Extension to a translation-invariant closed screen

Project onto the line through the base cut perpendicular to the
moving tangent. The preimage of the polygon is invariant along that
tangent, and equals the polygon near the cut. This construction uses
just the local translation property, also at an open side. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Angular
open Cone Cone.Slab.Slice MeasureTheory Metric
variable {n k : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {x : Fin (k+1) → Plane} {i : Fin (k+1)} {ρ : ℝ}

namespace RouteWall
def offset (p d y : Plane) : ℝ := inner ℝ d (p-y) / ‖d‖^2
def screen (p d : Plane) (K : Body) :=
  {y | y + offset p d y • d ∈ K.pts}

lemma closed (p d : Plane) (K : Body) : IsClosed (screen p d K) := by
  exact K.compact.isClosed.preimage (show Continuous (fun y => y + offset p d y • d) by
    unfold offset
    fun_prop)

lemma along {d : Plane} (hd : d ≠ 0) (p : Plane) (K : Body) :
    Invariant (screen p d K) (unitDir d) := by
  intro y s
  have he : offset p d (y+s • unitDir d) = offset p d y - s*‖d‖⁻¹ := by
    have hn := norm_ne_zero_iff.mpr hd
    rw [offset,offset,sub_add_eq_sub_sub,inner_sub_right,real_inner_smul_right,unitDir,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  change y + s • unitDir d + offset p d (y+s • unitDir d) • d ∈ K.pts ↔
    y + offset p d y • d ∈ K.pts
  rw [he,unitDir,smul_smul,sub_smul,add_assoc,add_sub_cancel]

omit [NeZero n] in
theorem uniform_screen (hρ : 0 < ρ) (p : Plane) {D : space n → Plane}
    (hc : ContinuousAt D 0) (hd : D 0 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧ ∀ z ∈ closedBall (0:space n) ε, D z ≠ 0 ∧
      ∀ y ∈ closedBall p ε, |offset p (D z) y| ≤ ρ := by
  have hf : ContinuousAt (fun a : space n × Plane => offset p (D a.1) a.2) (0,p) :=
    ((hc.comp (f:=Prod.fst) (x:=(0,p)) continuousAt_fst).inner
      (continuousAt_const.sub continuousAt_snd)).div
        ((hc.comp (f:=Prod.fst) (x:=(0,p)) continuousAt_fst).norm.pow 2)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))
  have hu : ∀ᶠ a : space n × Plane in 𝓝 (0,p), D a.1 ≠ 0 ∧ |offset p (D a.1) a.2| < ρ := by
    exact ((hc.comp (f:=Prod.fst) (x:=(0,p)) continuousAt_fst).eventually
      (eventually_ne_nhds hd)).and (hf.abs.eventually (gt_mem_nhds (by simpa [offset] using hρ)))
  obtain ⟨d,hd',h⟩ := nhds_basis_closedBall.mem_iff.mp hu
  refine ⟨min ρ d,lt_min hρ hd',min_le_left _ _,fun z hz => ?_⟩
  have he (y : Plane) (hy : y ∈ closedBall p (min ρ d)) :
      D z ≠ 0 ∧ |offset p (D z) y| < ρ :=
    h (a:=(z,y)) (by
      rw [mem_closedBall,Prod.dist_eq,max_le_iff]
      exact ⟨(mem_closedBall.mp hz).trans (min_le_right ..),
        (mem_closedBall.mp hy).trans (min_le_right ..)⟩)
  exact ⟨(he p (mem_closedBall_self (lt_min hρ hd').le)).1,fun y hy => (he y hy).2.le⟩

lemma update_mem {y : Plane} (hρ : 0 ≤ ρ) (hy : y ∈ closedBall (x i) ρ) :
    Function.update x i y ∈ closedBall x ρ := by
  rw [mem_closedBall,dist_pi_le_iff hρ]
  intro j
  by_cases he : j = i
  · subst j
    simpa using mem_closedBall.mp hy
  simpa [Function.update_of_ne he] using hρ

lemma replace_domain {p : Plane} {U : Set Plane} (hu : IsClosed U)
    (hm : ∀ y ∈ closedBall p ρ, y ∈ U ↔ y ∈ K.pts)
    (W V : Slab) {f : Plane → ℂ} (hf : Function.support f ⊆ closedBall p ρ)
    (T T' h : ℝ) (w : Foci) :
    (∫ y in K.pts, timed W V f T T' h w y) = ∫ y in U, timed W V f T T' h w y := by
  classical
  rw [← integral_indicator K.compact.isClosed.measurableSet,← integral_indicator hu.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  change K.pts.indicator (timed W V f T T' h w) y = U.indicator (timed W V f T T' h w) y
  by_cases hy : y ∈ closedBall p ρ
  · by_cases hk : y ∈ K.pts
    · rw [indicator_of_mem hk,indicator_of_mem ((hm y hy).mpr hk)]
    rw [indicator_of_notMem hk,indicator_of_notMem (mt (hm y hy).mp hk)]
  have hz : f y = 0 := by_contra fun he => hy (hf he)
  have ht : timed W V f T T' h w y = 0 := by simp [timed,hz]
  rw [Set.indicator_apply,Set.indicator_apply,ht,ite_self,ite_self]

end RouteWall
end Polygon.Transfer.NormalForm.Sectors
