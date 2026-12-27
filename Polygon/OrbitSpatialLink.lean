import Polygon.OrbitHexWaveSommerfeldKernelChain

/-! # A local bound at one pair of adjacent masks controls the trace

Only the input is cut off by each individual factor. To estimate a
factor we can restrict the output to the preceding input support,
including across the closing edge. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Tail MeasureTheory Set Filter Topology
variable {g : Plane → ℝ} {s u v : Set Plane} {a b : ℝ}
    {J K : SpatialKernel}

structure Link (g : Plane → ℝ) (s u : Set Plane) (J : SpatialKernel) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  vanishes : ∀ x y, y ∉ u → J x y = 0
  bound : ∀ x ∈ s, ∀ y, ‖J x y‖ ≤ a * g y

lemma Link.compose (L : Link g s u J a) (M : Link g u v K b)
    (hg : Integrable g) (hp : ∀ y, 0 ≤ g y) :
    Link g s v (contract J K) (a*b*(∫ y, g y)) := by
  refine ⟨mul_nonneg (mul_nonneg L.nonneg M.nonneg) (integral_nonneg hp),?_,?_⟩
  · intro x z hz
    simp [contract,fun y => M.vanishes y z hz]
  intro x hx z
  have hb := mul_nonneg M.nonneg (hp z)
  have he := (hg.const_mul a).mul_const (b * g z)
  have hu : ∀ᵐ y ∂volume, ‖J x y * K y z‖ ≤ a * g y * (b * g z) := by
    filter_upwards with y
    rw [norm_mul]
    by_cases hy : y ∈ u
    · exact mul_le_mul (L.bound x hx y) (M.bound y hy z) (norm_nonneg _)
        (mul_nonneg L.nonneg (hp _))
    rw [L.vanishes x y hy,norm_zero,zero_mul]
    exact mul_nonneg (mul_nonneg L.nonneg (hp _)) hb
  refine (norm_integral_le_of_norm_le he hu).trans_eq ?_
  rw [integral_mul_const,integral_const_mul]
  ring

lemma Link.closed (L : Link g s s J a) (hg : Integrable g) (hp : ∀ y, 0 ≤ g y) :
    ‖∫ x, J x x‖ ≤ a * ∫ x, g x := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.const_mul a)
  filter_upwards with x
  by_cases hx : x ∈ s
  · exact L.bound _ hx _
  rw [L.vanishes _ _ hx,norm_zero]
  exact mul_nonneg L.nonneg (hp _)

end Polygon.Hexagon.Packet.Spectral.Window
