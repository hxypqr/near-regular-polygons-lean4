import Polygon.SharpPerimeter
import Polygon.TailArcReal
import Polygon.JetSpan
import Polygon.SharpPaths

/-! # The perimeter jet as a consequence of short-time heat jets -/
noncomputable section
namespace Polygon.Sharp.Perimeter
open Filter Topology Finset Real
open scoped ContDiff ComplexConjugate

open OrbitMark OrbitFactor CornerRate Erosion ShapeRate

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

def heatJet (hn : 3 ≤ n) (hR : Regular n R) (x : space n) (k : ℕ) (t : ℝ) :=
  Wave.coeff (fun s => U (path hn hR x s) t) k

lemma jet_expansion {Ξ : Type} [MeasurableSpace Ξ] {L : Law Ξ} {a C : ℝ} {x : space n}
    (B : Motion L) (ha : 0 < a) (T : Straight L hn hR x a C)
    {k : ℕ} (hk : k ≤ n) :
    ∃ (A D : ℝ) (r : ℝ → ℝ), Tendsto r (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), heatJet hn hR x k t =
      A + √t * (-√π/2 * Wave.coeff (perimeter ∘ path hn hR x) k) + t*(D+r t) := by
  have h₁ : 0 < a^2/2 := by positivity
  have h₂ : a^2/2 < a^2 := half_lt_self (by positivity)
  have harc := T.sides.model.arc ha (B.upper_bound ha) B.bounded h₁ h₂ T.derivatives
  have hreg := T.regular _ hk
  have he := ShapeRate.row T.sides.model k hreg.1 hreg.2.1 hreg.2.2 harc
  let f := fun t => Wave.coeff (fun s => 4*π*t*T.sides.model.residual t s) k
  refine ⟨Wave.coeff (area ∘ path hn hR x) k,4*π*Wave.coeff T.sides.model.constant k,
    fun t => f t/t,?_,?_⟩
  · have hu := (harc.normalize.rate (half_lt_self h₁) k).mul
      (damp_limit (half_pos h₁) 1)
    rw [mul_zero] at hu
    apply hu.congr'
    filter_upwards with t
    change (f t / damp _ t) * (damp _ t * (t⁻¹)^1) = _
    rw [pow_one,←mul_assoc,div_mul_cancel₀ _ (damp_pos _ _).ne',div_eq_mul_inv]
  filter_upwards [he,self_mem_nhdsWithin] with t ht (hp : 0 < t)
  rw [heatJet,ht,mul_add,mul_div_cancel₀ _ hp.ne']
  unfold f
  ring

lemma perimeter_from_short {Ξ : Type} [MeasurableSpace Ξ] {L : Law Ξ} {a C : ℝ}
    {x y : space n} (B : Motion L) (ha : 0 < a)
    (Tx : Straight L hn hR x a C) (Ty : Straight L hn hR y a C)
    {k : ℕ} (hk : k ≤ n) (he : heatJet hn hR x k =ᶠ[𝓝[>] 0] heatJet hn hR y k) :
    Wave.coeff (perimeter ∘ path hn hR x) k = Wave.coeff (perimeter ∘ path hn hR y) k := by
  obtain ⟨A,D,f,hf,hx⟩ := jet_expansion B ha Tx hk
  obtain ⟨A',D',g,hg,hy⟩ := jet_expansion B ha Ty hk
  let b := -√π/2
  have hr := hf.sub hg
  rw [sub_self] at hr
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), (A-A') + √t •
      (b*(Wave.coeff (perimeter ∘ path hn hR x) k -
        Wave.coeff (perimeter ∘ path hn hR y) k)) +
      t • ((D-D')+(f t-g t)) ∈ (⊥ : Submodule ℝ ℝ) := by
    filter_upwards [he,hx,hy] with t h hx' hy'
    rw [Submodule.mem_bot,smul_eq_mul,smul_eq_mul]
    rw [hx',hy'] at h
    unfold b
    linarith only [h]
  have h := (JetSpan.extract hr hv).2.1
  rw [Submodule.mem_bot] at h
  have hb : b ≠ 0 := by unfold b; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hb)

end Polygon.Sharp.Perimeter
