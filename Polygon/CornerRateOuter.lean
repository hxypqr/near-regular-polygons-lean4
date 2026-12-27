import Polygon.CornerRateSupport
import Polygon.Erosion

/-! The actual supporting lines of the regular polygon, its outer
approximation of a compact path and its erosion by that path. -/

noncomputable section
namespace Polygon.CornerRate
open Real Set Metric Tangential MeasureTheory Filter Topology
open scoped Pointwise

def turn (n : ℕ) : ℝ := 2*π/n
def normal {n : ℕ} (i : Fin n) := (i.val:ℝ) * turn n + π/n

def shape (n : ℕ) (h : ℝ → ℝ) : Set Plane :=
  {x | ∀ i : Fin n, face (normal i) x ≤ h (normal i)}

def outer (n : ℕ) (H : Set Plane) := shape n (support H)
def shrink (n : ℕ) (s : ℝ) (H : Set Plane) := fun θ => apothem n - s * support H θ

variable {n : ℕ} {K : Body} {H : Set Plane} {R s : ℝ}

lemma turn_mem (hn : 3 ≤ n) : turn n ∈ Ioo 0 π := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  unfold turn
  exact ⟨by positivity,(div_lt_iff₀ hp).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le,pi_pos])⟩

lemma shape_const (n : ℕ) (r : ℝ) :
    shape n (fun _ => r) = circumscribed (directions n) (π/n) r := by
  ext x
  constructor
  · rintro h _ ⟨i,rfl⟩
    exact h i
  exact fun h i => h _ ⟨i,rfl⟩

theorem regular_shape (hn : 3 ≤ n) (hK : Regular n K) :
    K.pts = shape n (fun _ => apothem n) := by
  rw [shape_const,halfplanes hn hK]

theorem path_subset_outer (hc : IsCompact H) (hne : H.Nonempty) (n : ℕ) :
    H ⊆ outer n H :=
  fun _ hx i => (support_max hc hne (normal i)).choose_spec.2.2 _ hx

theorem outer_support (hc : IsCompact H) (hne : H.Nonempty) (i : Fin n) :
    support (outer n H) (normal i) = support H (normal i) := by
  obtain ⟨x,hx,he,_⟩ := support_max hc hne (normal i)
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,path_subset_outer hc hne _ hx,he⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hy i

theorem erosion_shape (hn : 3 ≤ n) (hK : Regular n K)
    (hc : IsCompact H) (hne : H.Nonempty) (hs : 0 ≤ s) :
    Erosion.erode K.pts s (convexHull ℝ H) = shape n (shrink n s H) := by
  rw [← Erosion.hull K.convex,regular_shape hn hK]
  ext x
  constructor
  · intro h i
    obtain ⟨y,hy,he,_⟩ := support_max hc hne (normal i)
    have hv := h y hy i
    rw [map_add,map_smul,smul_eq_mul,he] at hv
    exact le_sub_iff_add_le.mpr hv
  · intro h y hy i
    rw [map_add,map_smul,smul_eq_mul]
    have hi := (support_max hc hne (normal i)).choose_spec.2.2 y hy
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hs)).trans
      (le_sub_iff_add_le.mp (h i))

theorem outer_erosion (hn : 3 ≤ n) (hK : Regular n K)
    (hc : IsCompact H) (hne : H.Nonempty) (hs : 0 ≤ s) :
    Erosion.erode K.pts s H = Erosion.erode K.pts s (outer n H) := by
  refine Set.Subset.antisymm ?_ (fun x hx y hy => hx _ (path_subset_outer hc hne n hy))
  intro x hx y hy
  rw [Erosion.hull K.convex,erosion_shape hn hK hc hne hs] at hx
  rw [regular_shape hn hK]
  intro i
  rw [map_add,map_smul,smul_eq_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy i) hs)).trans
    (le_sub_iff_add_le.mp (hx i))

private lemma outer_area_pos (hn : 3 ≤ n) (hK : Regular n K)
    (hc : IsCompact H) (hne : H.Nonempty) (hR : 0 < R) (hs : H ⊆ closedBall 0 R) :
    volume.real (outer n H) ≤ (area K / (apothem n)^2)*R^2 := by
  have hap := (geom hn).2.2.2
  let r := R / apothem n
  have hr : 0 < r := div_pos hR hap
  have hsub : outer n H ⊆ r • K.pts := by
    rw [halfplanes hn hK,dilation _ _ _ hr,show r*apothem n = R by
      exact div_mul_cancel₀ _ hap.ne',← shape_const]
    intro x hx i
    apply (hx i).trans
    exact (le_norm_self _).trans (support_le hc hne _ hs)
  have hcomp : IsCompact (r • K.pts) := K.compact.smul r
  refine (measureReal_mono hsub hcomp.measure_ne_top).trans_eq ?_
  rw [Measure.real_def,Measure.addHaar_smul_of_nonneg volume hr.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← Measure.real_def]
  simp only [r,area,Plane,finrank_euclideanSpace,Fintype.card_fin]
  ring

theorem outer_area (hn : 3 ≤ n) (hK : Regular n K)
    (hc : IsCompact H) (hne : H.Nonempty) (hR : 0 ≤ R) (hs : H ⊆ closedBall 0 R) :
    volume.real (outer n H) ≤ (area K / (apothem n)^2)*R^2 := by
  have ht := ((step_lim.const_add R).pow 2).const_mul (area K / (apothem n)^2)
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  exact Eventually.of_forall fun i => outer_area_pos hn hK hc hne
    (add_pos_of_nonneg_of_pos hR (step_pos i))
    (hs.trans (closedBall_subset_closedBall (le_add_of_nonneg_right (step_pos i).le)))

end Polygon.CornerRate
