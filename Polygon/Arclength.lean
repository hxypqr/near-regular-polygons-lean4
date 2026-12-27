import Polygon.OuterPolygons

/-! Relative arclength of each contact on the corresponding side. -/
noncomputable section
namespace Polygon.Contact
open Real Tangential Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n]

theorem midpoint (hn : 3 ≤ n) (i : Fin n) :
    apothem n • normal n i =
      (1/2 : ℝ) • (vertex n i + vertex n (i+1)) := by
  have mid (r t d : ℝ) : (r * cos d) • ray 1 (t+d) =
      (1/2 : ℝ) • (ray r t + ray r (t+2*d)) := by
    rw [show t + 2*d = (t+d)+d by ring]
    apply PiLp.ext
    intro j
    fin_cases j
    · simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
      change r * cos d * (1 * cos (t+d)) = 1/2 * (r * cos t + r * cos (t+d+d))
      have h : cos t = cos (t+d)*cos d + sin (t+d)*sin d := by
        rw [← cos_sub,add_sub_cancel_right]
      rw [cos_add (t+d) d]
      linear_combination -(r/2)*h
    · simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
      change r * cos d * (1 * sin (t+d)) = 1/2 * (r * sin t + r * sin (t+d+d))
      have h : sin t = sin (t+d)*cos d - cos (t+d)*sin d := by
        rw [← sin_sub,add_sub_cancel_right]
      rw [sin_add (t+d) d]
      linear_combination -(r/2)*h
  rw [vertex_expr,vertex_expr,normal,apothem,mid]
  rcases turn hn i with h|h
  · rw [h]
  · rw [h]
    simp [ray,cos_sub_two_pi,sin_sub_two_pi]

namespace Frame
variable {w v : Fin n → Plane} {b : Fin n → ℝ} (h : Frame w b v)

def fraction (w v : Fin n → Plane) (b : Fin n → ℝ) (i : Fin n) (z : Plane) : ℝ :=
  (b (i-1) - dot (w (i-1)) z) / (b (i-1) - dot (w (i-1)) (v (i+1)))

include h
lemma positive_den (hn : 3 ≤ n) (i : Fin n) :
    0 < b (i-1) - dot (w (i-1)) (v (i+1)) :=
  sub_pos.mpr (h.strict (i-1) (i+1) (adjacent_ne hn i).2.2.symm
    (by rw [sub_add_cancel]; exact (adjacent_ne hn i).2.1))

theorem along (hn : 3 ≤ n) {z : Plane} (hz : z ∈ region w b) (i : Fin n)
    (hs : dot (w i) z = b i) :
    fraction w v b i z ∈ Icc (0:ℝ) 1 ∧
    dist z (v i) / dist (v (i+1)) (v i) = fraction w v b i z ∧
    z = v i + fraction w v b i z • (v (i+1) - v i) := by
  let a := fraction w v b i z
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (hz _)) (h.positive_den hn i).le
  have he : z = v i + a • (v (i+1) - v i) := by
    apply h.joint i
    · rw [map_add,map_smul,map_sub,smul_eq_mul,h.prev]
      have e := div_mul_cancel₀ (b (i-1) - dot (w (i-1)) z) (h.positive_den hn i).ne'
      unfold a fraction
      linarith
    · rw [map_add,map_smul,map_sub,h.start,h.finish,sub_self,smul_zero,add_zero,hs]
  have hl : dot (w (i+1)) (v i) < b (i+1) := by
    apply h.strict _ _ (adjacent_ne hn i).2.1.symm
    intro ht
    apply (adjacent_ne hn i).2.2
    exact sub_eq_iff_eq_add.mpr ht
  have ha' : a ≤ 1 := by
    have hz' := hz (i+1)
    rw [he,map_add,map_smul,map_sub,smul_eq_mul,h.start] at hz'
    nlinarith
  refine ⟨⟨ha,ha'⟩,?_,he⟩
  change dist z (v i) / _ = a
  have hd := dist_pos.mpr ((h.injective hn).ne (adjacent_ne hn i).2.1)
  rw [he,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha,← dist_eq_norm,
    mul_div_cancel_right₀ _ hd.ne']

end Frame

lemma half_dist (hn : 3 ≤ n) (i : Fin n) :
    dist (apothem n • normal n i) (vertex n i) / dist (vertex n (i+1)) (vertex n i) = 1/2 := by
  have hd := dist_pos.mpr ((vertex_injective hn).ne (Frame.adjacent_ne hn i).2.1)
  rw [midpoint hn,dist_eq_norm,
    show (1/2 : ℝ) • (vertex n i + vertex n (i+1)) - vertex n i =
      (1/2 : ℝ) • (vertex n (i+1) - vertex n i) by module,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), ← dist_eq_norm,
    mul_div_cancel_right₀ _ hd.ne']

def Plan.ratio {K R : Body} (p : Plan n K R) (i : Fin n) : ℝ :=
  dist (p.z i) (p.vertices i) / dist (p.vertices (i+1)) (p.vertices i)

theorem arclength {R : Body} (hn : 3 ≤ n) (hR : Regular n R) {K : ℕ → Body}
    (h : Approaches K R) (i : Fin n) :
    let p := fun k => marked hn hR (K k)
    Tendsto (fun k => (p k).ratio i) atTop (𝓝 (1/2 : ℝ)) ∧
    ∀ᶠ k in atTop, (p k).ratio i ∈ Ioo (0:ℝ) 1 ∧
      (p k).z i ∈ align (K k) R '' (K k).pts ∧
      (p k).z i = (p k).vertices i + (p k).ratio i •
        ((p k).vertices (i+1) - (p k).vertices i) ∧
      align (K k) R '' (Q hn hR (K k)).pts = convexHull ℝ (range (p k).vertices) := by
  intro p
  have hd : Tendsto (fun k => hausdorffDist (place (K k) (align (K k) R)).pts R.pts)
      atTop (𝓝 0) :=
    (show Tendsto _ _ _ from h).congr (fun k => (gap_attained (K k) R).choose_spec.symm)
  obtain ⟨_,hz,hv,he⟩ := convergence hn p hd
  have hne := dist_ne_zero.mpr ((vertex_injective hn).ne (Frame.adjacent_ne hn i).2.1)
  have hl : Tendsto (fun k => (p k).ratio i) atTop (𝓝 (1/2 : ℝ)) := by
    rw [← half_dist hn i]
    exact ((hz i).dist (hv i)).div ((hv (i+1)).dist (hv i)) hne
  refine ⟨hl,?_⟩
  filter_upwards [he,hl.eventually (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 < 1))] with k hk ht
  have hm := hk.2.2 i
  have hr : (p k).z i ∈ region (p k).w (p k).offset := (p k).contains _ hm
  obtain ⟨_,hrat,heq⟩ := hk.1.along hn hr i rfl
  refine ⟨ht,hm,?_,?_⟩
  · rw [Plan.ratio,hrat]
    exact heq
  · change align (K k) R '' (place ((p k).outer hn) (align (K k) R).symm).pts = _
    rw [place_cancel,hk.2.1,hk.1.hull hn]
end Polygon.Contact
