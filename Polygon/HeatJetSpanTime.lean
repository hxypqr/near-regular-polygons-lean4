import Polygon.HeatSampleTime
import Polygon.OrbitTransferTail

/-! # Unprojected Taylor jets of the actual marked heat trace
Finite sampling converts any algebraic linear functional into a real
analytic scalar function of positive time. Thus a nonempty open set of
times already gives the full positive-time span, at every order. -/

noncomputable section
namespace Polygon.HeatJetSpan
open Module OrbitMark OrbitFactor Tail Filter Topology Finset Real
variable {n : ℕ} [NeZero n] {R : Body}

/-- The dihedral action, with its explicit inverse. -/
def symmetry (n : ℕ) [NeZero n] : DihedralGroup n →* (↥(space n) ≃ₗ[ℝ] ↥(space n)) where
  toFun g := {
    toLinearMap := action n g
    invFun := action n g⁻¹
    left_inv := fun x => by
      change (action n g⁻¹ * action n g) x = x
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    right_inv := fun x => by
      change (action n g * action n g⁻¹) x = x
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change action n 1 x = x
    rw [map_one]
    rfl
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro x
    change action n (g*h) x = action n g (action n h x)
    rw [map_mul]
    rfl

abbrev polynomials (n k : ℕ) [NeZero n] := Wave.invariantJets (symmetry n) k

theorem mem_polynomials {f : space n → ℝ} {k : ℕ} :
    f ∈ polynomials n k ↔ Grid.Degree k f ∧ ∀ g, f ∘ action n g = f := Iff.rfl

/-- The raw trace has no time-dependent normalization. -/
def raw (hn : 3 ≤ n) (hR : Regular n R) (k : ℕ) (t : ℝ) :=
  Wave.jet k (fun x => heat (body hn hR x) t)

variable (hn : 3 ≤ n) (hR : Regular n R) (k : ℕ)

theorem raw_eq {t : ℝ} (ht : 0 < t) :
    raw hn hR k t = (4*π*t)⁻¹ • Wave.jet k (full hn hR t) := by
  have h := seriesOf_spec ((marked_estimates hn hR).heat t ht)
  have he : (fun x => heat (body hn hR x) t) = (4*π*t)⁻¹ • full hn hR t := by
    funext x
    change _ = (4*π*t)⁻¹ * (4*π*t * heat (body hn hR x) t)
    rw [inv_mul_cancel_left₀ (by positivity : 4*π*t ≠ 0)]
  rw [raw,he,Transfer.jet_eq (E:=↥(space n)) (h.const_smul (c:=(4*π*t)⁻¹)),
    Transfer.jet_eq (E:=↥(space n)) h]
  funext x
  rw [Pi.smul_apply,jet,jet,Finset.smul_sum]
  rfl

theorem full_degree (t : ℝ) : Grid.Degree k (Wave.jet k (full hn hR t)) := by
  change Wave.jet k (full hn hR t) ∈ Wave.jets ↥(space n) k
  apply Submodule.sum_mem
  exact fun j hj => Wave.degree_mono (Wave.part_degree _ j) (Nat.le_of_lt_succ (mem_range.mp hj))

theorem raw_mem {t : ℝ} (ht : 0 < t) : raw hn hR k t ∈ polynomials n k := by
  rw [raw_eq hn hR k ht]
  apply Submodule.smul_mem
  refine mem_polynomials.mpr ⟨full_degree hn hR k t,?_⟩
  have h := seriesOf_spec ((marked_estimates hn hR).heat t ht)
  have hi (g : DihedralGroup n) (x : space n) :
      full hn hR t (action n g x) = full hn hR t x := by
    rw [full,full,U,U,heat,heat,eigen_congr (body_congr hn hR x g)]
  rw [Transfer.jet_eq (E:=↥(space n)) h]
  intro g
  funext x
  simp only [Function.comp_apply,jet]
  apply sum_congr rfl
  intro j _
  exact invariant_diag (V:=↥(space n)) (G:=DihedralGroup n)
    (action n) _ h hi g j x

theorem analytic (Λ : Dual ℝ (↥(space n) → ℝ)) :
    AnalyticOnNhd ℝ (fun t => Λ (Wave.jet k (full hn hR t))) (Set.Ioi 0) := by
  obtain ⟨μ,hμ⟩ := Wave.finite_samples Λ k
  let f (a : Wave.Index ↥(space n) k) (t : ℝ) :=
    Wave.jet k (full hn hR t) (Wave.point ↥(space n) a)
  intro t ht
  have hf (a : Wave.Index ↥(space n) k) : AnalyticAt ℝ (f a) t := by
    let x := Wave.point ↥(space n) a
    have hs : AnalyticAt ℝ (fun u => ∑ j ∈ range (k+1),
        (marked_estimates hn hR).marked.fullSeries u j (fun _ => x)) t :=
      Finset.analyticAt_fun_sum _ fun j _ => time_diagonal hn hR ht j x
    apply hs.congr
    filter_upwards [lt_mem_nhds (show 0 < t from ht)] with u hu
    change _ = Wave.jet k (full hn hR u) x
    rw [Transfer.jet_eq (E:=↥(space n)) (seriesOf_spec ((marked_estimates hn hR).heat u hu))]
    rfl
  apply ((μ.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.pi hf)).congr
  exact Eventually.of_forall (fun u => hμ _ (full_degree hn hR k u))

theorem extend {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0)
    (Λ : Dual ℝ (↥(space n) → ℝ)) (hz : ∀ t ∈ I, Λ (raw hn hR k t) = 0) :
    ∀ t, 0 < t → Λ (Wave.jet k (full hn hR t)) = 0 := by
  obtain ⟨u,hu⟩ := hi
  have he : (fun t => Λ (Wave.jet k (full hn hR t))) =ᶠ[𝓝 u] (fun _ => (0:ℝ)) := by
    filter_upwards [ho.mem_nhds hu] with t ht
    have h := hz t ht
    have ht' : 0 < t := hp ht
    rw [raw_eq hn hR k ht',map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  exact fun _ ht => (analytic hn hR k Λ).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_Ioi _).isPreconnected (hp hu) he ht

theorem open_span {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Submodule.span ℝ (raw hn hR k '' I) =
      Submodule.span ℝ (raw hn hR k '' Set.Ioi 0) := by
  refine le_antisymm (Submodule.span_mono (Set.image_mono hp)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨t,ht,rfl⟩
  by_contra h
  obtain ⟨Λ,hΛ,hker⟩ := Submodule.exists_le_ker_of_notMem h
  have hz := extend hn hR k ho hi hp Λ (fun s hs => hker (Submodule.subset_span ⟨s,hs,rfl⟩))
  apply hΛ
  rw [raw_eq hn hR k ht,map_smul,hz t ht,smul_zero]

end Polygon.HeatJetSpan
