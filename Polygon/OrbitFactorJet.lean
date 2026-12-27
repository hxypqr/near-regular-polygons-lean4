import Polygon.OrbitFactorDiagonal

/-! # The linear part of an analytic factor is a finite marked jet

The algebraic input is the independence of the given centered generators
modulo products. Expand the analytic composition using ordered blocks.
Terms with two or more blocks are products and only the one-block
composition survives projection.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Filter Topology Finset Module OrbitMetric

variable {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V → ℝ} {n : ℕ}

abbrev Row (ι : Type) [Fintype ι] := (ι → ℝ) →L[ℝ] ℝ

structure Projection (p : ι → V → ℝ) where
  project : (V → ℝ) →ₗ[ℝ] Row ι
  constant : ∀ c, project (fun _ => c) = 0
  linear : ∀ A : Row ι, project (fun x => A (coords p x)) = A
  products : ∀ m, 2 ≤ m → ∀ u : Fin m → ι,
    project (fun x => ∏ j, coords p x (u j)) = 0

variable (J : Projection p)

omit [InnerProductSpace ℝ V] in
theorem Projection.higher {m : ℕ} (hm : 2 ≤ m) (q : (ι → ℝ) [×m]→L[ℝ] ℝ)
    (B : Fin m → ι → ℝ) :
    J.project (fun x => q (fun j i => B j i * coords p x i)) = 0 := by
  classical
  let e : ι → ι → ℝ := fun i => Pi.single i 1
  have hb (x : V) (j) :
      (fun i => B j i * coords p x i) =
        ∑ i, coords p x i • B j i • e i := by
    ext i
    simp [e,Finset.sum_apply,Pi.single_apply,mul_comm]
  have he : (fun x => q (fun j i => B j i * coords p x i)) =
      ∑ u : Fin m → ι, q (fun j => B j (u j) • e (u j)) •
        (fun x => ∏ j, coords p x (u j)) := by
    ext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [funext (hb x)]
    rw [q.map_sum (α:=fun _ => ι) (fun j i => coords p x i • B j i • e i)]
    refine sum_congr rfl (fun u _ => ?_)
    rw [q.map_smul_univ (fun j => coords p x (u j)) (fun j => B j (u j) • e (u j)),
      smul_eq_mul,mul_comm]
  rw [he,map_sum]
  exact sum_eq_zero fun u _ => by rw [map_smul,J.products _ hm,smul_zero]

def jet (n : ℕ) (P : FormalMultilinearSeries ℝ V ℝ) (x : V) :=
  ∑ k ∈ range (n+1), P k (fun _ => x)

variable {P : FormalMultilinearSeries ℝ V (ι → ℝ)} {d : ι → ℕ}

theorem Projection.term (hP : ∀ k x i, P k (fun _ => x) i =
      if k = d i then coords p x i else 0)
    (Q : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) {k : ℕ} (hk : 0 < k) :
    J.project (fun x => Q.comp P k (fun _ => x)) =
      J.project (fun x => Q 1 (fun _ => P k (fun _ => x))) := by
  classical
  have he : (fun x => Q.comp P k (fun _ => x)) =
      ∑ c : Composition k, fun x => Q c.length (P.applyComposition c (fun _ => x)) := by
    ext x
    simp only [FormalMultilinearSeries.comp,_root_.sum_apply,Finset.sum_apply,
      FormalMultilinearSeries.compAlongComposition_apply]
  rw [he,map_sum,sum_eq_single (Composition.single k hk)]
  · apply congrArg J.project
    ext x
    rw [P.applyComposition_single]
    exact Q.congr (Composition.single_length hk) (fun _ _ _ => rfl)
  · intro c _ hc
    have hm : 2 ≤ c.length := by
      have h := c.length_pos_of_pos hk
      have h' : c.length ≠ 1 := mt (Composition.eq_single_iff_length hk).mpr hc
      omega
    let B := fun j i => if c.blocksFun j = d i then (1:ℝ) else 0
    convert J.higher hm (Q c.length) B using 2
    ext x
    apply congrArg (Q c.length)
    ext j i
    change P (c.blocksFun j) (fun _ => x) i = _
    rw [hP]
    simp [B,ite_mul]
  · simp

theorem Projection.composition (hd : ∀ i, d i ≤ n)
    (hz : HasFPowerSeriesAt (coords p) P 0)
    (hP : ∀ k x i, P k (fun _ => x) i = if k = d i then coords p x i else 0)
    (Q : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) :
    J.project (jet n (Q.comp P)) =
      continuousMultilinearCurryFin1 ℝ (ι → ℝ) ℝ (Q 1) := by
  let A := continuousMultilinearCurryFin1 ℝ (ι → ℝ) ℝ (Q 1)
  have he (x : V) : ∑ k ∈ range (n+1), P k (fun _ => x) = coords p x := by
    ext i
    rw [Finset.sum_apply]
    simp only [hP,sum_ite_eq',mem_range,Nat.lt_succ_iff,hd,if_true]
  have hh : (fun x => A (coords p x)) =
      ∑ k ∈ range (n+1), fun x => A (P k (fun _ => x)) := by
    ext x
    rw [← he, map_sum, Finset.sum_apply]
  have hj : jet n (Q.comp P) = ∑ k ∈ range (n+1), fun x => Q.comp P k (fun _ => x) :=
    by ext x; rw [Finset.sum_apply]; rfl
  apply Eq.trans _ (J.linear A)
  rw [hj,hh,map_sum,map_sum]
  apply sum_congr rfl
  intro k _
  rcases k with _|k
  · simp only [FormalMultilinearSeries.comp_coeff_zero',hz.coeff_zero,J.constant]
  · exact J.term hP Q (Nat.succ_pos _)

theorem Projection.derivative [FiniteDimensional ℝ V] (hp : ∀ i, p i ∈ polys V)
    (hd : Degrees p n) {f : V → ℝ} {F : (ι → ℝ) → ℝ}
    {S : FormalMultilinearSeries ℝ V ℝ}
    (hf : HasFPowerSeriesAt f S 0) (hF : AnalyticAt ℝ F 0)
    (he : ∀ᶠ x in 𝓝 (0:V), f x = F (coords p x)) :
    HasStrictFDerivAt F (J.project (jet n S)) 0 := by
  obtain ⟨P,d,hz,hd',hP⟩ := coords_expansion hp hd
  obtain ⟨Q,hQ⟩ := hF
  have hQ' : HasFPowerSeriesAt F Q (coords p 0) := by rw [coords_zero];exact hQ
  have hj : jet n S = jet n (Q.comp P) := by
    ext x
    exact sum_congr rfl fun k _ => diag_unique hf (hQ'.comp hz) he k x
  rw [hj,J.composition hd' hz hP]
  exact hQ.hasStrictFDerivAt

end OrbitFactor
end Polygon
