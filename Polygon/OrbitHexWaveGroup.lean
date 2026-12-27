import Polygon.OrbitHexWaveMass

/-! The unitary half-wave group of the positive Dirichlet spectrum.
The spectral band has finite support for every h > 0. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Tail Filter Transfer
open scoped InnerProductSpace

variable (K : Body)

def speed (i : ℕ) := √(eigen K i)
def frequency (t : ℝ) (i : ℕ) := phase (-t * speed K i)

lemma bounded (t : ℝ) (i : ℕ) : ‖frequency K t i‖ ≤ 1 := (norm_phase _).le

def U (t : ℝ) : Operators (Mass K) :=
  (diagonal_exists (basis K) (frequency K t) 1 zero_le_one (bounded K t)).choose

lemma U_basis (t : ℝ) (i : ℕ) : U K t (basis K i) = frequency K t i • basis K i :=
  (diagonal_exists (basis K) (frequency K t) 1 zero_le_one (bounded K t)).choose_spec i

lemma U_bound (t : ℝ) : ‖U K t‖ ≤ 1 :=
  diagonal_norm (basis K) _ zero_le_one fun i => ⟨_,U_basis K t i,bounded K t i⟩

lemma ext_basis {A B : Operators (Mass K)} (he : ∀ i, A (basis K i) = B (basis K i)) :
    A = B := by
  apply ContinuousLinearMap.ext_on (s:=Set.range (basis K))
  · rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,(basis K).dense_span]
    rfl
  rintro _ ⟨i,rfl⟩
  exact he i

lemma group (s t : ℝ) : U K t * U K s = U K (t+s) := by
  apply ext_basis
  intro i
  change U K t (U K s (basis K i)) = _
  rw [U_basis,map_smul,U_basis,U_basis,smul_smul]
  simp only [frequency,neg_add,add_mul,phase_add,mul_comm]

lemma initial : U K 0 = 1 := by
  apply on_basis (basis K)
  intro i
  simp [U_basis,frequency,phase]

lemma preserves (t : ℝ) (v : Mass K) : ‖U K t v‖ = ‖v‖ := by
  have hh (s : ℝ) (w : Mass K) : ‖U K s w‖ ≤ ‖w‖ :=
    ((U K s).le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) (U_bound K _))
  refine (hh t v).antisymm ?_
  have hu := hh (-t) (U K t v)
  change ‖(U K (-t) * U K t) v‖ ≤ _ at hu
  rw [group,neg_add_cancel,initial] at hu
  exact hu

variable (C : Cutoff)

lemma chiBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ, ‖C.chi 3 ρ‖ ≤ M := by
  have hr : Continuous (fun t : ℝ => t ^ ((↑(3:ℕ):ℝ)/2)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by positivity))
  have hc : HasCompactSupport (C.chi 3) := C.band.compact.mul_right
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous (C.band.continuous.mul hr)
  exact ⟨M,(norm_nonneg _).trans (hM 0),hM⟩

def bandCoeff (h : ℝ) (i : ℕ) : ℂ := C.chi 3 (h*speed K i)

lemma bandBound (h : ℝ) (i : ℕ) : ‖bandCoeff K C h i‖ ≤ (chiBound C).choose := by
  rw [bandCoeff,Complex.norm_real]
  exact (chiBound C).choose_spec.2 _

def band (h : ℝ) : Operators (Mass K) :=
  (diagonal_exists (basis K) (bandCoeff K C h) _ (chiBound C).choose_spec.1
    (bandBound K C h)).choose

lemma band_basis (h : ℝ) (i : ℕ) : band K C h (basis K i) = bandCoeff K C h i • basis K i :=
  (diagonal_exists (basis K) (bandCoeff K C h) _ (chiBound C).choose_spec.1
    (bandBound K C h)).choose_spec i

lemma band_norm (h : ℝ) : ‖band K C h‖ ≤ (chiBound C).choose :=
  diagonal_norm (basis K) _ (chiBound C).choose_spec.1 fun i =>
    ⟨_,band_basis K C h i,bandBound K C h i⟩

lemma band_finite {h : ℝ} (hh : 0 < h) :
    ∃ N, ∀ i ≥ N, band K C h (basis K i) = 0 := by
  obtain ⟨b,hb⟩ := C.band.compact.isCompact.bddAbove
  have ht := (tendsto_sqrt_atTop.comp (eigen_diverges K)).const_mul_atTop hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop b))
  refine ⟨N,fun i hi => ?_⟩
  have hw : C.band.weight (h*speed K i) = 0 := by
    by_contra hn'
    exact (hN i hi).not_ge (hb (subset_tsupport _ hn'))
  rw [band_basis,bandCoeff,Cutoff.chi,hw,zero_mul,Complex.ofReal_zero,zero_smul]

end Polygon.Hexagon.Packet.Spectral
