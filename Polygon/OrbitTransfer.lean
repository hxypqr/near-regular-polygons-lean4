import Polygon.OrbitTransferCluster
import Polygon.OrbitEdgeChain

/-! # Constructing genuine wave inputs

A band test acts on the variational spectrum of the marked domain.
Its spectral support, multiplier and smoothness can all depend on the
semiclassical parameter. The proof obtains transfer from the fixed spectral gaps.
-/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Finset Module Tail OrbitMark OrbitFactor
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {ι : Type} [Fintype ι]

theorem heat_row (Z : Contours hn hR J) (S : MarkedSeries hn hR)
    (A : Invariants n ι) {t : ℝ} (ht : 0 < t) :
    A.presentationMap.project (Wave.jet n (full hn hR t)) = S.fullRow A t := by
  have he : Wave.jet n (full hn hR t) = jet n (S.fullSeries t) := by
    rw [jet_eq (E := ↥(space n)) (seriesOf_spec (Z.disks.heat ht))]
    funext x
    apply sum_congr rfl
    intro j hj
    have ht₁ := Z.disks.estimates.jets ht j x
    have ht₂ := S.convergence t ht j (Nat.le_of_lt_succ (mem_range.mp hj)) x
    refine tendsto_nhds_unique (ht₁.congr' (Eventually.of_forall fun i => ?_)) ht₂
    rw [← part_eq (E := ↥(space n)) (seriesOf_spec (Z.disks.estimates.finite i t ht)),
      ← part_eq (E := ↥(space n)) (S.expansion i t ht)]
  rw [he,S.project_full A ht]

theorem project_mem (Z : Contours hn hR J) (S : MarkedSeries hn hR)
    (A : Invariants n ι) {F : space n → ℝ}
    (hs : ContDiffAt ℝ (n:ℕ) F 0) (ht : Test hn hR F) :
    A.presentationMap.project (Wave.jet n F) ∈
      Submodule.span ℝ (S.fullRow A '' Set.Ioi 0) := by
  by_contra he
  obtain ⟨L,hL,hk⟩ := Submodule.exists_le_ker_of_notMem he
  apply hL
  apply annihilate Z (L.comp A.presentationMap.project) _ hs ht
  intro t hp
  rw [LinearMap.comp_apply,heat_row Z S A hp]
  exact hk (Submodule.subset_span ⟨t,hp,rfl⟩)

/-- The multiplier vanishes at high spectral parameter. Smoothness
is only used at positive eigenvalues and only to order n. -/
def BandTest (hn : 3 ≤ n) (hR : Regular n R) (B : ℝ → space n → ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ (φ : ℝ → ℝ) (c : ℝ),
    (∀ y > 0, ContDiffAt ℝ (n:ℕ) φ y) ∧ (∀ y > c, φ y = 0) ∧
    ∀ᶠ x in 𝓝 (0:space n), B h x = ∑' j, φ (roots hn hR j (h • x))

theorem BandTest.transfer (Z : Contours hn hR J) (S : MarkedSeries hn hR)
    (A : Invariants n ι) {B : ℝ → space n → ℝ} (d : ℕ)
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiffAt ℝ ∞ (B h) 0)
    (ht : BandTest hn hR B) :
    Wave.Transfer A.presentationMap (S.fullRow A) B d := by
  filter_upwards [hs,ht,self_mem_nhdsWithin] with h hs' ht' hp
  have hp' := (show 0 < h from hp).ne'
  have hx : ContDiffAt ℝ (n:ℕ) (fun x : space n => h⁻¹ • x) 0 := by fun_prop
  have hy : ContDiffAt ℝ (n:ℕ) (B h) (h⁻¹ • (0:space n)) := by
    rw [smul_zero]
    exact hs'.of_le (WithTop.coe_le_coe.mpr le_top)
  apply project_mem Z S A
  · exact contDiffAt_const.mul (hy.comp _ hx)
  obtain ⟨φ,c,hφ,hc,he⟩ := ht'
  refine ⟨fun y => h^d * φ y,c,fun y hy' => contDiffAt_const.mul (hφ y hy'),
    fun y hy' => by simp only [hc y hy',mul_zero],?_⟩
  have hm : Tendsto (fun x : space n => h⁻¹ • x) (𝓝 0) (𝓝 0) := by
    simpa using hx.continuousAt.tendsto
  filter_upwards [hm.eventually he] with x hx'
  simp only [hx',smul_inv_smul₀ hp',tsum_mul_left,Wave.trial]

structure Experiment (hn : 3 ≤ n) (hR : Regular n R) (d : ℕ) where
  count : ℕ
  weight : Fin count → ℝ
  covector : Fin count → Dual ℝ ↥(space n)
  trace : ℝ → space n → ℝ
  band : Wave.Band
  loss : ℝ
  estimates : Wave.Estimates trace weight covector band d loss
  test : BandTest hn hR trace

variable {d : ℕ}

def Experiment.input (C : Experiment hn hR d) (Z : Contours hn hR J)
    (S : MarkedSeries hn hR) (A : Invariants n ι) :
    Wave.Input A.presentationMap (S.fullRow A) d where
  count := C.count
  weight := C.weight
  covector := C.covector
  trace := C.trace
  band := C.band
  loss := C.loss
  estimates := C.estimates
  transfer := C.test.transfer Z S A d C.estimates.smooth

theorem Experiment.derive (C : Experiment hn hR d) (Z : Contours hn hR J)
    (S : MarkedSeries hn hR) (A : Invariants n ι) :
    Closing.Derivation n A.presentationMap (S.fullRow A) d
      (Wave.moment C.weight C.covector d) :=
  .wave (C.input Z S A)

end Transfer
end Polygon
