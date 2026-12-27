import Polygon.OrbitMarkGauge

/-! # The Euclidean slice of marked displacements

The linear subspace has two centroid equations and one rotational
equation. Its coordinates are the displacements after registration
and the explicit correction by the centroid and rotation.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
open Real Filter Topology Set

abbrev Lists (n : ℕ) := PiLp 2 (fun _ : Fin n => Plane)

def space (n : ℕ) : Submodule ℝ (Lists n) where
  carrier := {x | (∑ i, x i) = 0 ∧ (∑ i, inner ℝ (J (vertex n i)) (x i)) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    simp only [mem_setOf_eq,PiLp.add_apply,inner_add_right,Finset.sum_add_distrib,
      hx,hx',hy,hy',add_zero,and_self]
  smul_mem' := by
    rintro r x ⟨hx,hx'⟩
    simp only [mem_setOf_eq,PiLp.smul_apply,inner_smul_right,← Finset.smul_sum,
      ← Finset.mul_sum,hx,hx',smul_zero,mul_zero,and_self]

variable {n : ℕ} {R : Body}

def read (i : Fin n) : space n →L[ℝ] Plane :=
  (PiLp.proj 2 (fun _ : Fin n => Plane) i).comp (space n).subtypeL

theorem read_apply (i : Fin n) (x : space n) : read i x = x.val i := rfl

def mark (hn : 3 ≤ n) (R P : Body) : space n :=
  let w := vertices n P R
  ⟨WithLp.toLp 2 (diff w),diff_sum hn w,diff_angular w⟩

theorem read_mark (hn : 3 ≤ n) (R P : Body) (i : Fin n) :
    read i (mark hn R P) = diff (vertices n P R) i := rfl

theorem mark_limit (hn : 3 ≤ n) (hR : Regular n R)
    {K : ℕ → Body} (hK : ∀ j, NGon n (K j)) (ht : Approaches K R) :
    Tendsto (fun j => mark hn R (K j)) atTop (𝓝 0) := by
  have h : Tendsto (fun j => (mark hn R (K j)).val) atTop (𝓝 (0:Lists n)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => Plane) |>.tendsto _).comp
      (diff_limit hn hR hK ht)
  exact tendsto_subtype_rng.mpr h

def motion (n : ℕ) (P R : Body) : Plane ≃ᵢ Plane :=
  (optimal P R).trans (gauge (vertices n P R))

theorem realize (hn : 3 ≤ n) (hR : Regular n R) :
    ∃ r > 0, ∀ P, NGon n P → gap P R < r →
      let v := fun i => vertex n i + read i (mark hn R P)
      Function.Injective v ∧
      (motion n P R) '' P.pts.extremePoints ℝ = range v ∧
      (motion n P R) '' P.pts = convexHull ℝ (range v) := by
  obtain ⟨r,hr,h⟩ := labelled hn hR
  refine ⟨r,hr,fun P hP hp => ?_⟩
  obtain ⟨hi,he,_⟩ := h P hP hp
  let w := vertices n P R
  let v := fun i => vertex n i + read i (mark hn R P)
  have hv : v = gauge w ∘ w := by
    funext i
    change vertex n i + (gauge w (w i) - vertex n i) = gauge w (w i)
    abel
  have ht : motion n P R '' P.pts.extremePoints ℝ = range v := by
    rw [hv,range_comp]
    change ((gauge w) ∘ (optimal P R)) '' _ = gauge w '' range (vertices n P R)
    rw [Set.image_comp,he,aligned,place_extreme]
  have hin : Function.Injective v := hv.symm ▸ (gauge w).injective.comp hi
  refine ⟨hin,ht,?_⟩
  change (place P (motion n P R)).pts = convexHull ℝ (range v)
  rw [← ht,← place_extreme,extreme_hull (hP.place_body _)]

theorem read_bound (x : space n) (i : Fin n) : ‖read i x‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x.val i

end OrbitMark
end Polygon
