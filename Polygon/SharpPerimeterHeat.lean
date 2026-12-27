import Polygon.SharpPerimeterRecovery

/-! # A nonzero degree-n heat coefficient at arbitrarily small positive times -/
noncomputable section
namespace Polygon.Sharp.Perimeter
open Filter Topology Finset Real
open scoped ContDiff ComplexConjugate

open OrbitMark OrbitFactor CornerRate Erosion ShapeRate
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

omit [NeZero n] in
lemma scale_jet {f : space n → ℝ} (hf : AnalyticAt ℝ f 0) (x : space n)
    (k : ℕ) (r : ℝ) :
    Wave.coeff (fun s => f (s • (r • x))) k = r^k * Wave.coeff (fun s => f (s • x)) k := by
  obtain ⟨P,hP⟩ := hf
  refine (line_coeff (V:=↥(space n)) hP k (r • x)).trans ?_
  refine Eq.trans ?_ (congrArg (fun u => r^k*u) (line_coeff (V:=↥(space n)) hP k x).symm)
  rw [(P k).map_smul_univ (fun _ => r) (fun _ => x)]
  simp [smul_eq_mul]

set_option maxHeartbeats 600000 in
lemma heatJet_scale (hn : 3 ≤ n) (hR : Regular n R) {t : ℝ} (hp : 0 < t) (k : ℕ)
    (r : ℝ) (z : space n) :
    heatJet hn hR (r • z) k t = 4*π*t * (r^k * Wave.coeff (fun s => heat (path hn hR z s) t) k) := by
  have ha := (heat_observable hn hR hp).1
  let f := fun s => heat (path hn hR (r • z) s) t
  have hF : AnalyticAt ℝ f 0 := by
    have hu : ContDiffAt ℝ ω (fun v => heat (body hn hR v) t) ((0 : ℝ) • (r • z)) := by
      rw [zero_smul];exact ha.contDiffAt
    exact (hu.comp 0 (show ContDiffAt ℝ ω (fun s : ℝ => s • (r • z)) 0 by fun_prop)).analyticAt
  change Wave.coeff ((4*π*t) • f) k = _
  rw [coeff_scale (show regularCoeff k f from hF.contDiffAt.contDiffWithinAt)]
  exact congrArg (fun v => 4*π*t*v) (scale_jet ha z k r)

set_option maxHeartbeats 600000 in
theorem perimeter_from_heat (hn : 3 ≤ n) (hR : Regular n R) (x y : space n)
    {k : ℕ} (hk : k ≤ n)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ),
      Wave.coeff (fun s => heat (path hn hR x s) t) k =
      Wave.coeff (fun s => heat (path hn hR y s) t) k) :
    Wave.coeff (perimeter ∘ path hn hR x) k = Wave.coeff (perimeter ∘ path hn hR y) k := by
  have ht (z : space n) : Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Continuous (fun r : ℝ => r • z) by fun_prop).tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨r,hr,⟨Tx⟩,⟨Ty⟩⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (((ht x).eventually (Tail.marked_arcs hn hR)).and
      ((ht y).eventually (Tail.marked_arcs hn hR)))).exists
  have hscaled : heatJet hn hR (r • x) k =ᶠ[𝓝[>] 0] heatJet hn hR (r • y) k := by
    filter_upwards [he,self_mem_nhdsWithin] with t ht' (hp : 0 < t)
    rw [heatJet_scale hn hR hp,heatJet_scale hn hR hp,ht']
  have hp := perimeter_from_short (Construction.standardMotion Kernel.heat_diagonal)
    (by norm_num) Tx Ty hk hscaled
  have hs (z : space n) : Wave.coeff (perimeter ∘ path hn hR (r • z)) k =
      r^k * Wave.coeff (perimeter ∘ path hn hR z) k :=
    scale_jet (Tail.Fan.perimeter_analytic hn hR) z k r
  rw [hs,hs] at hp
  exact mul_left_cancel₀ (pow_ne_zero _ hr.ne') hp

theorem heat_distinguishes (hn : 3 ≤ n) (hR : Regular n R) {b : ℝ} (hb : 0 < b) :
    ∃ t ∈ Set.Ioo 0 b,
      Wave.coeff (fun s => heat (path hn hR (direction hn 1) s) t) n ≠
      Wave.coeff (fun s => heat (path hn hR (direction hn (half n)) s) t) n := by
  by_contra! h
  apply perimeter_distinguishes hn hR
  apply perimeter_from_heat hn hR _ _ le_rfl
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  exact h t ht

end Polygon.Sharp.Perimeter
