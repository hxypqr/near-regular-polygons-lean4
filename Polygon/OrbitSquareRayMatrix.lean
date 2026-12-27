import Polygon.OrbitSquareMatrix

/-! A similarity-transformed diagonal pair need not be symmetric at
positive scale. The trace and determinant still recover the squared
half-gap. Only the limiting matrix has to be symmetric. -/

noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology Matrix
variable {α : Type*} {l : Filter α} {M J : α → Mat} {u v : α → ℝ} {K : Mat}

def diagPair (u v : ℝ) : Mat := Matrix.diagonal ![u,v]

def Entries (l : Filter α) (M : α → Mat) (K : Mat) :=
  ∀ i j : Fin 2, Tendsto (fun t => M t i j) l (𝓝 (K i j))

theorem entries_iff : Entries l M K ↔ Tendsto M l (𝓝 K) := by
  constructor
  · exact fun h => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  · exact fun h i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j

theorem spectrum_conjugate {A : Mat} (hA : IsUnit A) (u v : ℝ) :
    Spectrum (A * diagPair u v * A⁻¹) u v := by
  rw [Spectrum, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A (Matrix.isUnit_iff_isUnit_det A |>.mp hA),
    one_mul, diagPair, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  rfl

theorem spectrum_limit (hK : K.IsSymm) (hJ : Entries l J K)
    (he : ∀ᶠ t in l, Spectrum (J t) (u t) (v t)) :
    Tendsto (fun t => ((u t - v t)/2)^2) l (𝓝 (value K)) := by
  have hj := entries_iff.mp hJ
  have ht : Tendsto (fun t => (J t).trace) l (𝓝 K.trace) :=
    (continuous_id.matrix_trace.tendsto K).comp hj
  have hd : Tendsto (fun t => (J t).det) l (𝓝 K.det) :=
    (continuous_id.matrix_det.tendsto K).comp hj
  have heq : value K = K.trace^2 / 4 - K.det := by
    rw [value, h, a, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, hK.apply 0 1]
    simp only [Matrix.diag_apply]
    ring
  rw [heq]
  apply (((ht.pow 2).div_const 4).sub hd).congr'
  filter_upwards [he] with t ht
  rw [ht.trace_det.1,ht.trace_det.2]
  ring

theorem similarity_limit (hK : K.IsSymm)
    (hm : ∀ᶠ t in l, IsUnit (M t))
    (hJ : Entries l (fun t => M t * diagPair (u t) (v t) * (M t)⁻¹) K) :
    Tendsto (fun t => ((u t - v t)/2)^2) l (𝓝 (value K)) :=
  spectrum_limit hK hJ <| hm.mono fun t ht => spectrum_conjugate ht (u t) (v t)

end Polygon.Square.MatrixSplit
