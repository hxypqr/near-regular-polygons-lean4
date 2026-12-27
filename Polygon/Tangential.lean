import Polygon.Basic
import Polygon.Scaling

/-! The intersection of the supporting half-planes with equally spaced
unit normals. The converse inclusion uses the two edge directions at a
vertex maximizing a separating functional. -/
noncomputable section
namespace Polygon.Tangential
open Real Set MeasureTheory
open scoped Pointwise

def face (t : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun x := cos t * x 0 + sin t * x 1
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

def ray (r t : ℝ) : Plane := !₂[r*cos t, r*sin t]

theorem eval (r a t : ℝ) : face a (ray r t) = r*cos (a-t) := by
  simp [face,ray,cos_sub]
  ring

lemma pair_injective {s t : ℝ} (hp : 0 < sin (t-s)) {x y : Plane}
    (h : face s x = face s y) (h' : face t x = face t y) : x = y := by
  simp only [face, LinearMap.coe_mk, AddHom.coe_mk] at h h'
  apply PiLp.ext
  intro i
  apply mul_left_cancel₀ hp.ne'
  rw [sin_sub]
  fin_cases i
  · change _ * (x 0) = _ * (y 0)
    linear_combination sin t * h - sin s * h'
  · change _ * (x 1) = _ * (y 1)
    linear_combination cos s * h' - cos t * h

lemma cone {x : Plane} {d r t : ℝ} (hd : 0 < d) (hd' : 3*d ≤ π) (hr : 0 < r)
    (h : face (t-d) x ≤ r*cos d) (k : face (t+d) x ≤ r*cos d) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    x = ray r t + a • (ray r (t+2*d) - ray r t) + b • (ray r (t-2*d) - ray r t) := by
  have hp : 0 < sin ((t+d)-(t-d)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hm := cos_lt_cos_of_nonneg_of_le_pi hd.le hd' (by linarith : d < 3*d)
  have hq : 0 < r*cos d - r*cos (3*d) := sub_pos.mpr (by gcongr)
  refine ⟨(r*cos d - face (t-d) x) / (r*cos d - r*cos (3*d)),
    (r*cos d - face (t+d) x) / (r*cos d - r*cos (3*d)),
    div_nonneg (sub_nonneg.mpr h) hq.le, div_nonneg (sub_nonneg.mpr k) hq.le, ?_⟩
  apply pair_injective hp <;>
    simp only [map_add, map_smul, map_sub, smul_eq_mul, eval,
      show t-d-t = -d by ring, show t+d-t = d by ring,
      show t-d-(t+2*d) = -(3*d) by ring, show t-d-(t-2*d) = d by ring,
      show t+d-(t+2*d) = -d by ring, show t+d-(t-2*d) = 3*d by ring,cos_neg] <;>
    (simp only [sub_self, mul_zero, add_zero, show r*cos (3*d)-r*cos d = -(r*cos d-r*cos (3*d)) by ring, mul_neg, div_mul_cancel₀ _ hq.ne']; ring)

lemma cos_bound {d x : ℝ} (hd : 0 < d) (h : d ≤ |x|) (hu : |x| ≤ 2*π-d) :
    cos x ≤ cos d := by
  rw [← cos_abs]
  rcases le_total |x| π with h₁ | h₁
  · exact cos_le_cos_of_nonneg_of_le_pi hd.le h₁ h
  rw [← cos_two_pi_sub |x|]
  exact cos_le_cos_of_nonneg_of_le_pi hd.le (by linarith) (by linarith)

variable {n : ℕ} {r d : ℝ}

def directions (n : ℕ) : Set ℝ := range (fun i : Fin n => (i.val:ℝ) * (2*π/n))
def circumscribed (S : Set ℝ) (φ b : ℝ) : Set Plane :=
  {x | ∀ t ∈ S, face (t + φ) x ≤ b}

lemma vertex_expr (i : Fin n) :
    vertex n i = ray (2*sin (π/n))⁻¹ (i.val * (2*π/n)) := by
  unfold vertex
  rw [show 2*π*i.val/n = i.val * (2*π/n) by ring]
  rfl

lemma all_faces (hd : 0 < d) (hd' : n*d = π) (hr : 0 < r) (i j : Fin n) :
    face (i.val * (2*d) + d) (ray r (j.val * (2*d))) ≤ r*cos d := by
  rw [eval]
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply cos_bound hd
  · rcases le_or_gt j.val i.val with hi | hi
    · have : (j.val:ℝ) ≤ i.val := by exact_mod_cast hi
      apply le_trans _ (le_abs_self _)
      nlinarith
    · have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hi
      apply le_trans _ (neg_le_abs _)
      nlinarith
  · have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    rw [abs_le]
    constructor <;> nlinarith [show 0 ≤ (j.val:ℝ)*d by positivity,
      show 0 ≤ (i.val:ℝ)*d by positivity]

lemma next_ray (hd' : n*d = π) (i : Fin n) :
    ∃ j : Fin n, ray r (i.val * (2*d) + 2*d) = ray r (j.val * (2*d)) := by
  by_cases h : i.val+1 < n
  · refine ⟨⟨i.val+1,h⟩,?_⟩
    simp only [Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  · have h' : (i.val:ℝ)+1 = n := by exact_mod_cast (show i.val+1=n by omega)
    refine ⟨⟨0,by omega⟩,?_⟩
    rw [show i.val * (2*d) + 2*d = 2*π by linear_combination 2*d*h' + 2*hd']
    simp [ray]

lemma prev_angle (hd' : n*d = π) (i : Fin n) :
    ∃ j : Fin n, i.val * (2*d) - 2*d = j.val * (2*d) ∨
      i.val * (2*d) - 2*d = j.val * (2*d) - 2*π := by
  by_cases h : 0 < i.val
  · refine ⟨⟨i.val-1,by omega⟩,Or.inl ?_⟩
    simp only [Nat.cast_sub h, Nat.cast_one]
    ring
  · refine ⟨⟨n-1,by omega⟩,Or.inr ?_⟩
    rw [show i.val = 0 by omega]
    simp only [Nat.cast_zero, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith

lemma adjacent {x : Plane} (hd' : n*d = π) (i : Fin n)
    (h : ∀ j : Fin n, face (j.val * (2*d) + d) x ≤ r*cos d) :
    face (i.val * (2*d) - d) x ≤ r*cos d ∧
    ∃ j : Fin n, ray r (i.val * (2*d) - 2*d) = ray r (j.val * (2*d)) := by
  obtain ⟨j,hj|hj⟩ := prev_angle hd' i
  · refine ⟨?_,j,by rw [hj]⟩
    rw [show i.val * (2*d) - d = j.val * (2*d) + d by linarith]
    exact h j
  · refine ⟨?_,j,by rw [hj]; simp [ray,cos_sub_two_pi,sin_sub_two_pi]⟩
    rw [show i.val * (2*d) - d = j.val * (2*d) + d - 2*π by linarith]
    simpa [face,cos_sub_two_pi,sin_sub_two_pi] using h j

lemma inside {x : Plane} (hn : 3 ≤ n) (hd : 0 < d) (hd' : n*d = π) (hr : 0 < r)
    (h : ∀ j : Fin n, face (j.val * (2*d) + d) x ≤ r*cos d)
    {S : Set Plane} (hv : Convex ℝ S) (hclosed : IsClosed S)
    (hp : ∀ i : Fin n, ray r (i.val * (2*d)) ∈ S) : x ∈ S := by
  by_contra hbad
  obtain ⟨L,b,hL,hx⟩ := geometric_hahn_banach_closed_point hv hclosed hbad
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin n => L (ray r (j.val * (2*d)))) Finset.univ_nonempty
  obtain ⟨hprev,j,hj⟩ := adjacent hd' i h
  obtain ⟨k,hk⟩ := next_ray (r := r) hd' i
  have h3 : 3*d ≤ π := by
    rw [← hd']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd.le
  obtain ⟨a,c,ha,hc,hx'⟩ := cone hd h3 hr hprev (h i)
  rw [hx',hk,hj,map_add,map_add,map_smul,map_smul,map_sub,map_sub,smul_eq_mul,smul_eq_mul] at hx
  linarith [hL _ (hp i), mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr
    (hi k (Finset.mem_univ k))), mul_nonpos_of_nonneg_of_nonpos hc
    (sub_nonpos.mpr (hi j (Finset.mem_univ j)))]

def apothem (n : ℕ) : ℝ := (2 * sin (π/n))⁻¹ * cos (π/n)

lemma geom (hn : 3 ≤ n) :
    0 < π/n ∧ n*(π/n) = π ∧ 0 < (2 * sin (π/n))⁻¹ ∧ 0 < apothem n := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hm : (n:ℝ)*(π/n) = π := mul_div_cancel₀ _ hn0.ne'
  have hd : 0 < π/n := by positivity
  have ht : π/n < π/2 := by nlinarith
  have hs := sin_pos_of_pos_of_lt_pi hd (by linarith)
  have hc := cos_pos_of_mem_Ioo (show π/n ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,ht⟩)
  unfold apothem
  exact ⟨hd,hm,by positivity,by positivity⟩

theorem halfplanes {R : Body} (hn : 3 ≤ n) (hR : Regular n R) :
    R.pts = circumscribed (directions n) (π/n) (apothem n) := by
  obtain ⟨hd,hd',hr,_⟩ := geom hn
  have he : 2*π/n = 2*(π/n) := by ring
  ext x
  constructor
  · intro hx t ht
    obtain ⟨i,rfl⟩ := ht
    rw [hR.2] at hx
    suffices h : convexHull ℝ (range (vertex n)) ⊆
        {y | face (i.val * (2*π/n) + π/n) y ≤ apothem n} from h hx
    refine convexHull_min ?_ (convex_halfSpace_le (face _).isLinear _)
    rintro _ ⟨j,rfl⟩
    rw [vertex_expr,he]
    exact all_faces hd hd' hr i j
  · intro hx
    apply inside hn hd hd' hr _ R.convex R.compact.isClosed
    · intro i
      rw [← he, ← vertex_expr i, hR.2]
      exact subset_convexHull ℝ (range (vertex n)) ⟨i,rfl⟩
    · intro i
      rw [← he]
      exact hx _ ⟨i,rfl⟩

lemma dilation (S : Set ℝ) (φ b : ℝ) {a : ℝ} (ha : 0 < a) :
    a • circumscribed S φ b = circumscribed S φ (a*b) := by
  rw [← image_smul]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ t ht
    rw [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hy t ht) ha.le
  · intro h
    refine ⟨a⁻¹ • x, ?_, smul_inv_smul₀ ha.ne' x⟩
    intro t ht
    rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ ha]
    exact h t ht

lemma isometry_area (K : Body) (e : Plane ≃ᵢ Plane) :
    volume.real (e '' K.pts) = volume.real K.pts := by
  have h := Scaling.isometry_integral e ((e '' K.pts).indicator (fun _ => (1:ℝ)))
  have he : (fun x => (e '' K.pts).indicator (fun _ => (1:ℝ)) (e x)) =
      K.pts.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ K.pts
    · rw [indicator_of_mem (mem_image_of_mem e hx),indicator_of_mem hx]
    · have hy : e x ∉ e '' K.pts := by
        rintro ⟨y,hy,he⟩
        exact hx ((e.injective he) ▸ hy)
      rw [indicator_of_notMem hy,indicator_of_notMem hx]
  rw [he,integral_indicator K.compact.measurableSet,
    integral_indicator (K.compact.image e.continuous).measurableSet] at h
  simpa using h.symm

/-- Equality data for a tangential body up to Euclidean motion and positive dilation. -/
def Homothetic (K : Body) (S : Set ℝ) : Prop :=
  ∀ φ : ℝ, ∃ e : Plane ≃ᵢ Plane, ∃ b > 0, e '' K.pts = circumscribed S φ b

theorem rigidity {R K : Body} (hn : 3 ≤ n) (hR : Regular n R)
    (ha : 0 < volume.real R.pts) (he : volume.real K.pts = volume.real R.pts)
    (h : Homothetic K (directions n)) : Congruent K R := by
  obtain ⟨e,b,hb,heq⟩ := h (π/n)
  have hpos := (geom hn).2.2.2
  let a := b / apothem n
  have ha' : 0 < a := div_pos hb hpos
  have hscale : e '' K.pts = a • R.pts := by
    rw [halfplanes hn hR,dilation _ _ _ ha',show a*apothem n = b by
      exact div_mul_cancel₀ _ hpos.ne']
    exact heq
  have harea := (isometry_area K e).trans he
  rw [hscale, Measure.real_def, Measure.addHaar_smul_of_nonneg volume ha'.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real_def] at harea
  simp only [Plane,finrank_euclideanSpace,Fintype.card_fin] at harea
  have hsq : a^2 = 1 := mul_right_cancel₀ ha.ne' (harea.trans (one_mul _).symm)
  have : a = 1 := by nlinarith
  exact ⟨e, by simpa [this] using hscale⟩

end Polygon.Tangential
