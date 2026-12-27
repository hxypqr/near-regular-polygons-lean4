import Polygon.OrbitRouteRadial

/-! # Uniform admissibility of radial translations at a corner slot -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.NearTable
open Real Set Filter Topology OrbitMark OrbitFactor Angular
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n} {p : Plane} {u : ℝ}

theorem radial_shift (H : NearTable z K) (hu : |u| < dist p (point (i+1) z))
    (hp : dist p (point (i+1) z) + |u| < 3/4) :
    p + u • unitDir (p-point (i+1) z) ∈ interior K.pts ↔ p ∈ interior K.pts := by
  let d := dist p (point (i+1) z)
  have hd : 0 < d := (abs_nonneg _).trans_lt hu
  have he : 0 < (d+u)/d := div_pos (by unfold d; linarith [(abs_lt.mp hu).1]) hd
  have hr : (d+u)/d * d < 3/4 := by
    rw [div_mul_cancel₀ _ hd.ne']
    unfold d
    linarith [le_abs_self u]
  have hs : p + u • unitDir (p-point (i+1) z) =
      point (i+1) z + ((d+u)/d) • (p-point (i+1) z) := by
    rw [unitDir,←dist_eq_norm,smul_smul,add_div,div_self hd.ne',div_eq_mul_inv,
      add_smul,one_smul]
    change p + (u * d⁻¹) • (p-point (i+1) z) = _
    abel
  rw [hs]
  exact H.radial_scale (by linarith [abs_nonneg u]) he hr

end Polygon.Transfer.Shear.Billiard.NearTable

namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Angular Metric
variable {n k : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {C : CornerPlan e T X} {i : Fin n} {p : Plane} {d : ℝ}

def RadialDomain (hn : 3 ≤ n) (hK : Regular n K) (i : Fin n) (p : Plane) (d : ℝ) :=
  ∀ z ∈ closedBall (0:space n) d, ∀ y ∈ closedBall p d,
    d < dist y (point (i+1) z) ∧ dist y (point (i+1) z) < 1/2 ∧
    ∀ u : ℝ, |u| ≤ d →
      (y + u • unitDir (y-point (i+1) z) ∈ interior (body hn hK z).pts ↔
        y ∈ interior (body hn hK z).pts)

lemma RadialDomain.mono {d' : ℝ} (h : RadialDomain hn hK i p d) (hd : d' ≤ d) :
    RadialDomain hn hK i p d' := by
  intro z hz y hy
  obtain ⟨h₁,h₂,h₃⟩ := h z (closedBall_subset_closedBall hd hz) y (closedBall_subset_closedBall hd hy)
  exact ⟨hd.trans_lt h₁,h₂,fun u hu => h₃ u (hu.trans hd)⟩

theorem radial_domain (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hK : Regular n K)
    (hne : p ≠ tip (i+1)) (hp : dist p (tip (i+1)) < 1/2) :
    ∃ d : ℝ, 0 < d ∧ RadialDomain hn hK i p d := by
  have hh := dist_pos.mpr hne
  have hc : Continuous (fun a : space n × Plane => dist a.2 (point (i+1) a.1)) := by
    unfold point
    fun_prop
  have hu : ∀ᶠ a : space n × Plane in 𝓝 (0,p),
      dist p (tip (i+1))/2 < dist a.2 (point (i+1) a.1) ∧
      dist a.2 (point (i+1) a.1) < 1/2 ∧ NearTable a.1 (body hn hK a.1) := by
    have ha := (hc.tendsto (0,p)).eventually (Ioo_mem_nhds (half_lt_self hh) hp)
    filter_upwards [ha,(continuous_fst.tendsto ((0:space n),p)).eventually (near_tables h₅ hK)]
      with a ha hb using ⟨ha.1,ha.2,hb⟩
  obtain ⟨ρ,hρ,hb⟩ := nhds_basis_closedBall.mem_iff.mp hu
  let d := min ρ (dist p (tip (i+1))/2)
  have hd : d ≤ ρ := min_le_left _ _
  have he : d ≤ dist p (tip (i+1))/2 := min_le_right _ _
  refine ⟨d,lt_min hρ (half_pos hh),fun z hz y hy => ?_⟩
  have ha : (z,y) ∈ closedBall ((0:space n),p) ρ := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le ((mem_closedBall.mp hz).trans hd) ((mem_closedBall.mp hy).trans hd)
  obtain ⟨h₁,h₂,H⟩ := hb ha
  dsimp only at h₁ h₂ H
  exact ⟨he.trans_lt h₁,h₂,fun u h => H.radial_shift ((h.trans he).trans_lt h₁) (by linarith)⟩

theorem CornerPlan.radial_domains (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hK : Regular n K)
    (h : C.Located K) {j : Fin (k+1)} (hj : j ∈ C.cuts) (ht : T j < 1/2) :
    ∃ d : ℝ, 0 < d ∧ RadialDomain hn hK (e j) (X (previous j)) d ∧
      RadialDomain hn hK (e j) (X j) d := by
  rw [← C.corner _ hj,cornerTime] at ht
  obtain ⟨a,ha,hA⟩ := radial_domain h₅ hn hK (i:=e j) (h.off (previous j) _)
    ((le_add_of_nonneg_right dist_nonneg).trans_lt ht)
  obtain ⟨b,hb,hB⟩ := radial_domain h₅ hn hK (i:=e j) (h.off j _)
    ((le_add_of_nonneg_left dist_nonneg).trans_lt ht)
  exact ⟨min a b,lt_min ha hb,hA.mono (min_le_left ..),hB.mono (min_le_right ..)⟩

end Polygon.Transfer.NormalForm.Sectors
