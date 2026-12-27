import Polygon.OrbitSpatialWaveGreen

/-! # The Dirichlet wave equation implies the modal ODEs

Trial fields and their time derivatives live in the fixed ambient space.
Only the spatial trial field must vanish on the boundary. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open Real Set Filter Topology Tail
open scoped InnerProductSpace
variable {K : Body} {T t : ℝ}
open MeasureTheory

def TraceLap (K : Body) (f d : Ambient) : Prop :=
  ∀ r : ℂ →L[ℝ] ℝ, ∃ u : Plane → ℝ, Trials.Smooth u ∧ (∀ x ∈ frontier K.pts, u x = 0) ∧
    (∀ᵐ x ∂volume, r (f x) = u x) ∧ (∀ᵐ x ∂volume, r (d x) = Strict.lap u x)

lemma TraceLap.modal {f d : Ambient} (H : TraceLap K f d) (i : ℕ) :
    coeff K i (restrictWave K d) = -(speed K i:ℂ)^2 * coeff K i (restrictWave K f) := by
  have h (r : ℂ →L[ℝ] ℝ) :
      r (coeff K i (restrictWave K d)) = r (-eigen K i • coeff K i (restrictWave K f)) := by
    obtain ⟨u,hu,hb,hf,hd⟩ := H r
    rw [map_smul,smul_eq_mul]
    exact real_lap K i f d r hu hb hf hd
  have he : speed K i ^ 2 = eigen K i := Real.sq_sqrt (eigen_nonneg _ _)
  rw [← Complex.ofReal_pow,he,← Complex.ofReal_neg,← Complex.real_smul]
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

lemma coeff_deriv (K : Body) (i : ℕ) {u : ℝ → Ambient} {v : Ambient} (h : HasDerivAt u v t) :
    HasDerivAt (fun s => coeff K i (restrictWave K (u s))) (coeff K i (restrictWave K v)) t := by
  simp_rw [restrict_coeff]
  exact ((innerSL ℂ (mode K i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem forced_of_field {u v d g : ℝ → Ambient}
    (hu : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt u (v t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt v (g t + d t) t)
    (hd : ∀ t ∈ Icc (0:ℝ) T, TraceLap K (u t) (d t)) :
    Forced K T (restrictWave K ∘ u) (restrictWave K ∘ v) (restrictWave K ∘ g) where
  velocity i t ht := coeff_deriv K i (hu t ht)
  dynamics i t ht := by
    have h := coeff_deriv K i (hv t ht)
    have he : coeff K i (restrictWave K (g t + d t)) =
        coeff K i (restrictWave K (g t)) + coeff K i (restrictWave K (d t)) := by
      rw [map_add,coeff,inner_add_right]
      rfl
    rw [he,(hd t ht).modal i,neg_mul,← sub_eq_add_neg] at h
    exact h

end Polygon.Hexagon.Packet.Spectral.Evolution
