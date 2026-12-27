import Polygon.OrbitSquareDomainFrame
import Polygon.TailFanInverse

/-! # An ambient bi-Lipschitz extension of the actual bilinear square map

The two reference coordinates are clipped only beyond twice the width
of the centered square. On a whole open neighborhood of the square the
map stays polynomial. Small coefficients make the global displacement
a contraction.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Filter Topology Square.Domain Set
open scoped NNReal RealInnerProductSpace

def axis₁ : Plane →ₗ[ℝ] ℝ := innerₗ Plane (frame 1 0)
def axis₂ : Plane →ₗ[ℝ] ℝ := innerₗ Plane (frame 0 1)

lemma axis₁_apply (p : Plane) : axis₁ p = X p - 1/2 := by
  rw [X,face_frame,add_sub_cancel_right,real_inner_comm]
  rfl

lemma axis₂_apply (p : Plane) : axis₂ p = Y p - 1/2 := by
  rw [Y,tangent_frame,add_sub_cancel_right,real_inner_comm]
  rfl

lemma frame_of_axes (p : Plane) : axis₁ p • frame 1 0 + axis₂ p • frame 0 1 = p := by
  rw [axis₁_apply,axis₂_apply]
  apply Eq.trans _ (frame_coords p)
  ext i
  fin_cases i <;> simp [frame] <;> ring

lemma axis₁_frame (s t : ℝ) : axis₁ (frame s t) = s := by
  rw [axis₁_apply,X_frame,add_sub_cancel_right]

lemma axis₂_frame (s t : ℝ) : axis₂ (frame s t) = t := by
  rw [axis₂_apply,Y_frame,add_sub_cancel_right]

def mapSquare (x : Slice) (p : Plane) := bilinear x (axis₁ p) (axis₂ p)

lemma mapSquare_frame (x : Slice) (s t : ℝ) :
    mapSquare x (frame s t) = bilinear x s t := by
  rw [mapSquare,axis₁_frame,axis₂_frame]

def clip (s : ℝ) := max (-1) (min s 1)

lemma clip_eq {s : ℝ} (h : |s| < 1) : clip s = s := by
  rw [abs_lt] at h
  rw [clip,min_eq_left h.2.le,max_eq_right h.1.le]

lemma clip_bound (s : ℝ) : |clip s| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

def displacement (x : Slice) (p : Plane) :=
  axis₁ p • (colA x - frame 1 0) + axis₂ p • (colB x - frame 0 1) +
    (2 * clip (axis₁ p) * clip (axis₂ p)) • cross x

def wide := {p : Plane | |axis₁ p| < 1 ∧ |axis₂ p| < 1}

lemma wide_open : IsOpen wide :=
  (isOpen_lt axis₁.continuous_of_finiteDimensional.abs continuous_const).inter
    (isOpen_lt axis₂.continuous_of_finiteDimensional.abs continuous_const)

lemma reference_subset {R : Body} (hR : Regular 4 R) : R.pts ⊆ wide := by
  intro p hp
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := (Square.Domain.mem_iff hR p).mp hp
  unfold wide
  simp only [mem_setOf_eq,axis₁_apply,axis₂_apply,abs_lt]
  constructor <;> constructor <;> linarith

lemma displacement_eq {x : Slice} (hx : det x ≠ 0) {p : Plane} (hp : p ∈ wide) :
    p + displacement x p = mapSquare x p := by
  rw [mapSquare,bilinear,← cross_eq hx,displacement,clip_eq hp.1,clip_eq hp.2]
  conv => lhs; lhs; rw [← frame_of_axes p]
  module

private lemma axis_lipschitz (a b : ℝ) (h : a*a + b*b = 1) :
    LipschitzWith 1 (innerₗ Plane (frame a b)) := by
  have hn : ‖frame a b‖ = 1 := by
    have he : ‖frame a b‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,frame_inner,h]
    nlinarith [norm_nonneg (frame a b)]
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,← map_sub,dist_eq_norm,NNReal.coe_one,one_mul]
  change |⟪frame a b, p - q⟫| ≤ ‖p - q‖
  simpa only [hn,one_mul] using abs_real_inner_le_norm (frame a b) (p-q)

private lemma clip_product {a b d e r : ℝ} (ha : |a-d| ≤ r) (hb : |b-e| ≤ r) :
    |2 * clip a * clip b - 2 * clip d * clip e| ≤ 4*r := by
  have hl : LipschitzWith 1 clip := (LipschitzWith.id.min_const 1).const_max (-1)
  have h (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using hl.dist_le_mul x y
  rw [show 2*clip a*clip b - 2*clip d*clip e =
    2*((clip a-clip d)*clip b+clip d*(clip b-clip e)) by ring,abs_mul]
  have h₀ := abs_add_le ((clip a-clip d)*clip b) (clip d*(clip b-clip e))
  rw [abs_mul,abs_mul] at h₀
  have h₁ := mul_le_of_le_one_right (abs_nonneg (clip a - clip d)) (clip_bound b)
  have h₂ := mul_le_of_le_one_left (abs_nonneg (clip b - clip e)) (clip_bound d)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [h a d,h b e]

private lemma contract {x : Slice}
    (hA : ‖colA x - frame 1 0‖ < 1/16) (hB : ‖colB x - frame 0 1‖ < 1/16)
    (hC : ‖cross x‖ < 1/16) : LipschitzWith (1/2) (displacement x) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h₁ : |axis₁ p-axis₁ q| ≤ dist p q := by
    simpa only [axis₁,Real.dist_eq,NNReal.coe_one,one_mul] using
      (axis_lipschitz 1 0 (by norm_num)).dist_le_mul p q
  have h₂ : |axis₂ p-axis₂ q| ≤ dist p q := by
    simpa only [axis₂,Real.dist_eq,NNReal.coe_one,one_mul] using
      (axis_lipschitz 0 1 (by norm_num)).dist_le_mul p q
  rw [dist_eq_norm,displacement,displacement,add_sub_add_comm,add_sub_add_comm,
    ← sub_smul,← sub_smul,← sub_smul]
  apply le_trans (norm_add_le _ _)
  apply le_trans (add_le_add_left (norm_add_le _ _) _)
  simp only [norm_smul,Real.norm_eq_abs]
  have ha := mul_le_mul h₁ hA.le (norm_nonneg _) dist_nonneg
  have hb := mul_le_mul h₂ hB.le (norm_nonneg _) dist_nonneg
  have hc := mul_le_mul (clip_product h₁ h₂) hC.le (norm_nonneg _) (by positivity)
  norm_num
  linarith [dist_nonneg (x:=p) (y:=q)]

private lemma continuous_coord {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] Params) (i : Fin 5) :
    Continuous (fun x => T x i) :=
  ((LinearMap.proj i).comp T).continuous_of_finiteDimensional

lemma continuous_frame {V : Type} [TopologicalSpace V] {f g : V → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => frame (f x) (g x)) := by
  change Continuous ((WithLp.toLp 2) ∘ (fun x => ![c/2*(f x-g x),c/2*(f x+g x)]))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma contraction : ∀ᶠ x in 𝓝 (0:Slice), LipschitzWith (1/2) (displacement x) := by
  have h (i : Fin 5) : Continuous (coord i) :=
    continuous_coord (V:=↥(space 4)) chart.symm.toLinearMap i
  have hA : Continuous colA := by
    unfold colA
    apply continuous_frame <;> simp only [l,a,b,z] <;> fun_prop
  have hB : Continuous colB := by
    unfold colB
    apply continuous_frame <;> simp only [l,a,b,z] <;> fun_prop
  have hC : Continuous cross := by
    unfold cross
    apply continuous_frame
    · unfold u; fun_prop
    · unfold v; fun_prop
  have h₁ : ‖colA 0 - frame 1 0‖ < 1/16 := by norm_num [colA,l,a,b,z,coord]
  have h₂ : ‖colB 0 - frame 0 1‖ < 1/16 := by norm_num [colB,l,a,b,z,coord]
  have h₃ : ‖cross 0‖ < 1/16 := by
    have he : cross 0 = 0 := by ext i; fin_cases i <;> simp [cross,u,v,coord,frame]
    rw [he]
    norm_num
  filter_upwards [(hA.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds h₁),
    (hB.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds h₂),
    hC.norm.continuousAt.eventually (gt_mem_nhds h₃)] with x hx hy hz
  exact contract hx hy hz

theorem ambient : ∀ᶠ x in 𝓝 (0:Slice), ∃ H : Plane ≃ₜ Plane,
    LipschitzWith (1+1/2) H ∧ LipschitzWith 2 H.symm ∧ EqOn H (mapSquare x) wide := by
  filter_upwards [contraction,positive] with x hx hp
  obtain ⟨T,hT,hS,he⟩ := Tail.Fan.invert hx
  exact ⟨⟨T,hT.continuous,hS.continuous⟩,hT,hS,
    fun p h => (he p).trans (displacement_eq hp.ne' h)⟩

end OrbitFactor.Quad.Physical
end Polygon
