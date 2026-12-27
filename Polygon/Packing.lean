import Polygon.Sandwich
import Polygon.Regular

/-! A shortcut for exact spectra. An input of bounded diameter gives a
uniform area bound by the leading heat coefficient. A lower bound for
the inradius then bounds the competitor's diameter by disk packing.
No second eigenvalue bound is used in this route. -/
noncomputable section
namespace Polygon.Selection
open MeasureTheory Metric Real Set Filter Topology

lemma area_of_iso {n : ℕ} {R : Body} (A : ErosionInputs n R)
    {P K : Body} (he : eigen P = eigen K) : area P = area K := by
  have h : scaled P = scaled K := by funext s; simp only [scaled,U,heat,he]
  exact tendsto_nhds_unique (A.leading P) (by rw [h]; exact A.leading K)

lemma near_diameter {P R : Body} (h : gap P R < 1) : diam P.pts ≤ diam R.pts + 2 := by
  obtain ⟨e,he⟩ := exists_lt_of_ciInf_lt (f := fun e : Plane ≃ᵢ Plane =>
    hausdorffDist (e '' P.pts) R.pts) h
  have hn := hausdorffEDist_ne_top_of_nonempty_of_bounded (P.nonempty.image e)
    R.nonempty (P.compact.image e.continuous).isBounded R.compact.isBounded
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  obtain ⟨u,hu,hxu⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem e hx) he hn
  obtain ⟨v,hv,hyv⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem e hy) he hn
  rw [← e.dist_eq]
  linarith [dist_le_diam_of_mem R.compact.isBounded hu hv, dist_triangle (e x) u (e y),
    dist_triangle u v (e y), dist_comm (e y) v]

lemma small_disks {K : Body} {x c : Plane} {r : ℝ} (hx : x ∈ K.pts)
    (hb : ball c r ⊆ K.pts) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    ball (c + t • (x-c)) (r/2) ⊆ K.pts := by
  intro y hy
  have ht1 : 0 < 1-t := by linarith
  let w := (1-t)⁻¹ • (y - (c + t • (x-c)))
  have hw : ‖w‖ < r := by
    rw [mem_ball,dist_eq_norm] at hy
    have hr : 0 < r := by linarith [norm_nonneg (y - (c + t • (x-c)))]
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (1-t)⁻¹), inv_mul_lt_iff₀ ht1]
    nlinarith
  have hmem : c+w ∈ K.pts := hb (by simpa [mem_ball,dist_eq_norm] using hw)
  have he : (1-t) • (c+w) + t • x = y := by
    rw [smul_add, show (1-t) • w = y - (c + t • (x-c)) from smul_inv_smul₀ ht1.ne' _]
    module
  exact he ▸ K.convex hmem hx ht1.le ht (sub_add_cancel _ _)

def disk (r : ℝ) := volume.real (ball (0 : Plane) r)

lemma disk_eq (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = disk r := by
  unfold disk
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume _ hr,
    Measure.addHaar_ball volume 0 hr]

lemma area_upper (P : Body) {D : ℝ} (hd : diam P.pts ≤ D) : area P ≤ disk (D+1) := by
  obtain ⟨x,hx⟩ := P.nonempty
  have h : P.pts ⊆ ball x (D+1) := fun y hy =>
    mem_ball.mpr ((dist_le_diam_of_mem P.compact.isBounded hy hx).trans_lt
      (hd.trans_lt (lt_add_one _)))
  have hn := (diam_nonneg (s := P.pts)).trans hd
  rw [← disk_eq x (by linarith : 0 ≤ D+1)]
  exact measureReal_mono h measure_ball_ne_top

lemma pack {r : ℝ} (hr : 0 < r) {N : ℕ} (hn : 0 < N)
    {K : Body} {x c : Plane} (hx : x ∈ K.pts) (hb : ball c r ⊆ K.pts)
    (hfar : 2 * N * r ≤ dist x c) : (N:ℝ) * disk (r/2) ≤ area K := by
  let t (i : Fin N) : ℝ := (i.val:ℝ)/(2*N)
  let center (i : Fin N) := c + t i • (x - c)
  let disks (i : Fin N) := ball (center i) (r/2)
  have hN : 0 < (2:ℝ)*N := by positivity
  have hsub : (⋃ i, disks i) ⊆ K.pts := by
    refine iUnion_subset fun i => small_disks hx hb (by unfold t; positivity) ?_
    have hi : (i.val:ℝ) < N := by exact_mod_cast i.isLt
    exact (div_le_iff₀ hN).mpr (by linarith)
  have hdist (i j : Fin N) (h : i < j) : Disjoint (disks i) (disks j) := by
    apply ball_disjoint_ball
    have hi : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
    have hs : 1/(2*(N:ℝ)) ≤ t j - t i := by
      unfold t
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    have ht : t i ≤ t j := sub_nonneg.mp ((by positivity : 0 ≤ 1/(2*(N:ℝ))).trans hs)
    unfold center
    rw [dist_add_left, dist_comm, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ht), ← dist_eq_norm, add_halves]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs dist_nonneg)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hN,mul_comm]
    exact hfar
  have hdis : Pairwise (Function.onFun Disjoint disks) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hdist i j h
    exact (hdist j i h).symm
  have hle := measureReal_mono (μ := volume) hsub K.compact.measure_lt_top.ne
  rw [measureReal_iUnion_fintype hdis (fun i => measurableSet_ball)
    (fun _ => measure_ball_ne_top)] at hle
  simpa [area, disks, disk_eq _ (half_pos hr).le] using hle

lemma diameter_of_area {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ∃ D : ℝ, ∀ K : Body, area K ≤ A → (∃ c, ball c r ⊆ K.pts) → diam K.pts ≤ D := by
  have hpos : 0 < disk (r/2) := ENNReal.toReal_pos
    (measure_ball_pos volume (0:Plane) (half_pos hr)).ne' measure_ball_ne_top
  obtain ⟨n, hn⟩ := exists_nat_gt (A / disk (r/2))
  have h : A < ((n+1:ℕ):ℝ) * disk (r/2) :=
    (div_lt_iff₀ hpos).mp (hn.trans (by simp))
  refine ⟨2 * (2 * ((n+1:ℕ):ℝ) * r), ?_⟩
  rintro K hK ⟨c,hc⟩
  have hnear (x) (hx : x ∈ K.pts) : dist x c < 2 * ((n+1:ℕ):ℝ) * r :=
    lt_of_not_ge fun hf => h.not_ge ((pack hr (Nat.succ_pos n) hx hc hf).trans hK)
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  linarith [hnear x hx,hnear y hy,dist_triangle x c y,dist_comm c y]

end Polygon.Selection
