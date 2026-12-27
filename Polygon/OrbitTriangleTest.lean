import Polygon.OrbitLowTriangle

/-! # Testing the projected jet on directions with zero average

At orders two and three every nonlinear term in the composition
contains a linear block. Such blocks vanish in directions of average
zero. At first order the evaluation works for any direction. -/
noncomputable section
namespace Polygon.OrbitFactor.Low
open Filter Topology Finset Module OrbitMark OrbitMetric

variable {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {k n : ℕ}

lemma singleton_block (hk : k ≤ 3) (c : Composition k) (hm : 2 ≤ c.length) :
    ∃ j, c.blocksFun j = 1 := by
  by_contra! h
  have hl : ∑ _ : Fin c.length, (2:ℕ) ≤ ∑ j, c.blocksFun j :=
    sum_le_sum fun j _ => by
      have hp : 0 < c.blocksFun j := c.blocks_pos' j.val j.isLt
      have he := h j
      omega
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,c.sum_blocksFun] at hl
  omega

lemma short_composition (P : FormalMultilinearSeries ℝ V (ι → ℝ))
    (Q : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (x : V)
    (hk : 0 < k) (hk' : k ≤ 3) (hx : k = 1 ∨ P 1 (fun _ => x) = 0) :
    Q.comp P k (fun _ => x) =
      (continuousMultilinearCurryFin1 ℝ (ι → ℝ) ℝ (Q 1)) (P k (fun _ => x)) := by
  classical
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply]
  rw [sum_eq_single (Composition.single k hk)]
  · rw [P.applyComposition_single]
    exact Q.congr (Composition.single_length hk) (fun _ _ _ => rfl)
  · intro c _ hc
    have hm : 2 ≤ c.length := by
      have h := c.length_pos_of_pos hk
      have h' : c.length ≠ 1 := mt (Composition.eq_single_iff_length hk).mpr hc
      omega
    have ht := c.length_le
    obtain ⟨j,hj⟩ := singleton_block hk' c hm
    apply (Q c.length).map_coord_zero j
    change P (c.blocksFun j) (fun _ => x) = 0
    rw [hj]
    exact hx.resolve_left (by omega)
  · simp

variable [NeZero n] {A : Invariants n ι}
    {P : FormalMultilinearSeries ℝ ↥(space n) (ι → ℝ)} {d : ι → ℕ}

lemma linear_block_zero (hP : ∀ k x i, P k (fun _ => x) i =
      if k = d i then coords A.p x i else 0)
    {x : space n} (hx : (∑ g : DihedralGroup n, action n g x) = 0) :
    P 1 (fun _ => x) = 0 := by
  let L := continuousMultilinearCurryFin1 ℝ ↥(space n) (ι → ℝ) (P 1)
  have he (g : DihedralGroup n) : L (action n g x) = L x := by
    ext i
    change P 1 (fun _ => action n g x) i = P 1 (fun _ => x) i
    rw [hP,hP,coords,coords,A.invariant]
  have hs := congrArg L hx
  rw [map_sum,map_zero] at hs
  simp only [he,sum_const,card_univ] at hs
  exact (smul_eq_zero.mp hs).resolve_left (Fintype.card_pos.ne')


lemma evaluate_invariant (A : Invariants n ι)
    (hz : HasFPowerSeriesAt (coords A.p) P 0) (hd : ∀ i, d i ≤ n)
    (hP : ∀ k x i, P k (fun _ => x) i = if k = d i then coords A.p x i else 0)
    {f : space n → ℝ} {S : FormalMultilinearSeries ℝ ↥(space n) ℝ}
    (hf : HasFPowerSeriesAt f S 0)
    (hi : ∀ g : DihedralGroup n, ∀ᶠ p in 𝓝 (0:space n), f (action n g p) = f p)
    (x : space n) (hk : 0 < k) (hk' : k ≤ 3)
    (hx : k = 1 ∨ (∑ g : DihedralGroup n, action n g x) = 0) :
    A.projection.project (jet n S) (P k (fun _ => x)) = S k (fun _ => x) := by
  obtain ⟨F,⟨Q,hQ⟩,he⟩ := factor (V:=↥(space n)) (G:=DihedralGroup n)
      A.generates A.invariant hf.analyticAt hi
  have hQ' : HasFPowerSeriesAt F Q (coords A.p 0) := by rw [coords_zero];exact hQ
  have he' (j : ℕ) (y : space n) := diag_unique hf (hQ'.comp hz) he j y
  have hj : jet n S = jet (V := ↥(space n)) n (Q.comp P) := by
    ext y
    exact sum_congr rfl fun j _ => he' j y
  rw [hj,A.projection.composition hd hz hP,he' k x]
  exact (short_composition (V:=↥(space n)) P Q x hk hk' (hx.imp_right (linear_block_zero hP))).symm

theorem evaluate_row (A : Invariants n ι) (D : Directions ↥(space n) ι n)
    (hD : Computes A D) (hz : HasFPowerSeriesAt (coords A.p) P 0) (hd : ∀ i, d i ≤ n)
    (hP : ∀ k x i, P k (fun _ => x) i = if k = d i then coords A.p x i else 0)
    {f : space n → ℝ} (hf : AnalyticAt ℝ f 0)
    (hi : ∀ g : DihedralGroup n, ∀ᶠ p in 𝓝 (0:space n), f (action n g p) = f p)
    (x : space n) (hk : 0 < k) (hk' : k ≤ 3)
    (hx : k = 1 ∨ (∑ g : DihedralGroup n, action n g x) = 0) :
    geom D (fun i s => f (s • D.dir i)) (P k (fun _ => x)) =
      Wave.coeff (fun s => f (s • x)) k := by
  obtain ⟨S,hS⟩ := hf
  have he : geom D (fun i s => f (s • D.dir i)) = D.row S := by
    unfold geom Directions.row
    exact sum_congr rfl fun i _ => congrArg (fun r : ℝ => r • D.weight i)
      (line_coeff (V:=↥(space n)) hS (D.order i) (D.dir i))
  rw [he,← hD]
  exact (evaluate_invariant A hz hd hP hS hi x hk hk' hx).trans
    (line_coeff (V:=↥(space n)) hS k x).symm

end Polygon.OrbitFactor.Low
