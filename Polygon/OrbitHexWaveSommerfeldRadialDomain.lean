import Polygon.OrbitHexWaveSommerfeldRadialBound
import Polygon.OrbitRouteRadialDomain

/-! Radial integration on the actual domain of a perturbed polygon.
The logarithmic variation is geometrically realized by an admissible
translation on each ray of the local corner chart. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real MeasureTheory Set Filter Topology Metric OrbitMark OrbitFactor Shear Shear.Billiard Angular
variable {n : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {p : Plane} {i : Fin n} {d r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]


lemma RadialDomain.exp_shift (H : RadialDomain hn hK i p d) (hd : 0 < d)
    {z : space n} (hz : z ∈ closedBall 0 d) {y : Plane} (hy : y ∈ closedBall p d)
    {u : ℝ} (hu : |exp u - 1| ≤ d) :
    Radial.point (point (i+1) z) y u ∈ interior (body hn hK z).pts ↔
      y ∈ interior (body hn hK z).pts := by
  obtain ⟨ha,hb,he⟩ := H z hz y hy
  let c := point (i+1) z
  have hc : 0 < dist y c := hd.trans ha
  have h : |(exp u - 1) * dist y c| ≤ d := by
    rw [abs_mul,abs_of_pos hc]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by unfold c;linarith)).trans hu
  have hp : Radial.point c y u = y + ((exp u - 1) * dist y c) • unitDir (y-c) := by
    rw [Radial.point,unitDir,← dist_eq_norm,smul_smul,mul_assoc,mul_inv_cancel₀ hc.ne',
      mul_one,sub_smul,one_smul]
    abel
  change Radial.point c y u ∈ _ ↔ _
  rw [hp]
  exact he _ h

def RadialPatch (hn : 3 ≤ n) (hK : Regular n K) (i : Fin n) (p : Plane) (d δ : ℝ) : Prop :=
  ∀ z ∈ closedBall (0:space n) δ, ∀ u ∈ Icc (-δ) δ, ∀ y : Plane,
    Radial.point (point (i+1) z) y u ∈ closedBall p δ →
      y ∈ closedBall p d ∧
      (Radial.point (point (i+1) z) y u ∈ interior (body hn hK z).pts ↔
        y ∈ interior (body hn hK z).pts)

theorem RadialDomain.patch (H : RadialDomain hn hK i p d) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ RadialPatch hn hK i p d δ := by
  obtain ⟨a,ha,he⟩ := Radial.patch (tip (i+1)) p hd
  have hq : ∀ᶠ z in 𝓝 (0:space n), point (i+1) z ∈ closedBall (tip (i+1)) a :=
    (point_smooth (n:=n) (i+1)).continuousAt.eventually (closedBall_mem_nhds _ ha)
  obtain ⟨b,hb,hu⟩ := nhds_basis_closedBall.mem_iff.mp hq
  have hf : Continuous (fun u : ℝ => |exp u - 1|) := by fun_prop
  have hq' : ∀ᶠ u : ℝ in 𝓝 0, |exp u - 1| < d :=
    (hf.tendsto 0).eventually (gt_mem_nhds (by simpa using hd))
  obtain ⟨r,hr,hv⟩ := nhds_basis_closedBall.mem_iff.mp hq'
  let δ := min (min d a) (min b r)
  have h₀ : 0 < δ := lt_min (lt_min hd ha) (lt_min hb hr)
  have h₁ : δ ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : δ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,h₀,h₁,fun z hz u h y hy => ?_⟩
  have hp : y ∈ closedBall p d :=
    he _ (hu (closedBall_subset_closedBall h₃ hz)) u (abs_le.mp ((abs_le.mpr h).trans h₂))
      y (closedBall_subset_closedBall h₂ hy)
  have hn' : u ∈ closedBall (0:ℝ) r := by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    exact (abs_le.mpr h).trans h₄
  exact ⟨hp,H.exp_shift hd (closedBall_subset_closedBall h₁ hz) hp (hv hn').le⟩

end Polygon.Transfer.NormalForm.Sectors

