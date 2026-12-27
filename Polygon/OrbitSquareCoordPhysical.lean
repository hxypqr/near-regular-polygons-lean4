import Polygon.OrbitSquareDimensionUpper
import Polygon.TailArcPerimeter

/-! # Actual side-axis Gram data for a marked square

The normalized side axes are (r,r) and (−r,r), where r is the radius of
the unit square. The alternating displacement is the vector in the
bilinear term. Applying the inverse affine matrix to it gives u and v.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Real Filter Topology

def c := 2 * radius 4
lemma c_pos : 0 < c := mul_pos (by norm_num) (radius_pos (by decide))

lemma c_sq : c^2 = 2 := by
  norm_num [c,radius,Real.sin_pi_div_four]
  field_simp
  norm_num

def a (x : Slice) := c * coord 0 x
def b (x : Slice) := c * coord 2 x
def z (x : Slice) := -2*c * coord 1 x
def u (x : Slice) := -c * (coord 3 x + coord 4 x)
def v (x : Slice) := c * (coord 3 x - coord 4 x)
def l (x : Slice) := 1 + a x
def w (x : Slice) := u x ^2 + v x ^2
def d (x : Slice) := u x ^2 - v x ^2
def det (x : Slice) := l x ^2 - b x ^2 - (1/4 : ℝ) * z x ^2

def frame (s t : ℝ) : Plane := !₂[c/2*(s-t),c/2*(s+t)]

lemma frame_inner (s t p q : ℝ) :
    inner ℝ (frame s t) (frame p q) = s*p + t*q := by
  simp [frame,PiLp.inner_apply,Fin.sum_univ_two]
  linear_combination ((s*p+t*q)/2) * c_sq

lemma frame_wedge (s t p q : ℝ) :
    Selection.wedge (frame s t) (frame p q) = s*q - t*p := by
  simp [frame,Selection.wedge]
  linear_combination ((s*q-t*p)/2) * c_sq

def colA (x : Slice) : Plane := frame (l x + b x) (z x / 2)
def colB (x : Slice) : Plane := frame (z x / 2) (l x - b x)
def cross (x : Slice) : Plane := frame (u x) (v x)

def areaShift (x : Slice) := |Selection.wedge (colA x) (colB x)| - 1
def gramB (x : Slice) := (1/4:ℝ) * (‖colA x‖^2 - ‖colB x‖^2)
def gramZ (x : Slice) := inner ℝ (colA x) (colB x)
def gramU (x : Slice) := ((l x - b x)*u x - z x/2*v x) / det x
def gramV (x : Slice) := ((l x + b x)*v x - z x/2*u x) / det x

lemma determinant (x : Slice) : Selection.wedge (colA x) (colB x) = det x := by
  rw [colA,colB,frame_wedge,det]
  ring

lemma gramB_eq (x : Slice) : gramB x = l x * b x := by
  rw [gramB,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,colA,colB,
    frame_inner,frame_inner]
  ring

lemma gramZ_eq (x : Slice) : gramZ x = l x * z x := by
  rw [gramZ,colA,colB,frame_inner]
  ring

lemma det_zero : det 0 = 1 := by simp [det,l,a,b,z,coord]

private lemma contin {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] Params) (i : Fin 5) :
    Continuous (fun x => T x i) :=
  ((LinearMap.proj i).comp T).continuous_of_finiteDimensional

set_option maxHeartbeats 600000 in
lemma positive : ∀ᶠ x in 𝓝 (0 : Slice), 0 < det x := by
  have hc (i : Fin 5) : Continuous (coord i) :=
    contin (V:=↥(space 4)) chart.symm.toLinearMap i
  have h : Continuous det := by unfold det l a b z; fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (show 0 < det 0 by rw [det_zero]; exact zero_lt_one))

lemma cross_eq {x : Slice} (hx : det x ≠ 0) :
    cross x = gramU x • colA x + gramV x • colB x := by
  ext i
  fin_cases i <;> simp [gramU,gramV,colA,colB,cross,frame] <;>
    field_simp <;> unfold det <;> ring

def signs : Fin 4 → ℝ × ℝ := ![(1/2,-1/2),(1/2,1/2),(-1/2,1/2),(-1/2,-1/2)]

def bilinear (x : Slice) (X Y : ℝ) : Plane :=
  X • colA x + Y • colB x + (2*X*Y) • (gramU x • colA x + gramV x • colB x)

set_option maxHeartbeats 1200000 in
lemma transform (x : Slice) (i : Fin 4) :
    Tail.Fan.displaced x i =
      (signs i).1 • colA x + (signs i).2 • colB x +
        (2*(signs i).1*(signs i).2) • cross x := by
  obtain ⟨t,rfl⟩ := chart.surjective x
  have h0 : vertex 4 0 = !₂[c/2,0] := by simp [vertex_coords,OrbitMark.angle,c]
  have h1 : vertex 4 1 = !₂[0,c/2] := by
    have h : OrbitMark.angle (1:Fin 4) = π/2 := by norm_num [OrbitMark.angle]; ring
    simp [vertex_coords,h,c]
  have h2 : vertex 4 2 = !₂[-(c/2),0] := by
    have h : OrbitMark.angle (2:Fin 4) = π := by norm_num [OrbitMark.angle]; ring
    simp [vertex_coords,h,c]
  have h3 : vertex 4 3 = !₂[0,-(c/2)] := by
    have h : OrbitMark.angle (3:Fin 4) = π/2+π := by norm_num [OrbitMark.angle]; ring
    simp [vertex_coords,h,c,cos_add_pi,sin_add_pi]
  have hr (j : Fin 4) : read j (chart t) = entries t j := rfl
  have e (j : Fin 5) : coord j (chart t) = t j := congrFun (chart.symm_apply_apply t) j
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [Tail.Fan.displaced,hr,h0,h1,h2,h3,entries,colA,colB,cross,frame,l,a,b,z,u,v,e,signs] <;>
    ring_nf <;> simp [c_sq] <;> ring

theorem vertices : ∀ᶠ x in 𝓝 (0 : Slice), ∀ i,
    Tail.Fan.displaced x i = bilinear x (signs i).1 (signs i).2 := by
  filter_upwards [positive] with x hx i
  rw [transform,bilinear,cross_eq hx.ne']

def paper : Fin 7 → Slice → ℝ := seven areaShift gramB gramZ gramU gramV

end OrbitFactor.Quad.Physical
end Polygon
