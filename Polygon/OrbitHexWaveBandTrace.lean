import Polygon.OrbitHexWaveGroup

/-! Exact equality of the variational spectral trace with the trace
of the band-limited propagator on the spatial mass space. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Tail Transfer OrbitMark Finset
open scoped InnerProductSpace

variable (K : Body) (C : Cutoff) {h : ℝ}

def bandTrace (h : ℝ) (A : Operators (Mass K)) :=
  Strict.trace (basis K) (A * band K C h)

lemma bandTrace_fin (N : ℕ) (hn : ∀ i ≥ N, band K C h (basis K i) = 0)
    (A : Operators (Mass K)) :
    bandTrace K C h A = ∑ i ∈ range N, ⟪basis K i,A (band K C h (basis K i))⟫_ℂ := by
  unfold bandTrace Strict.trace
  refine tsum_eq_sum (s:=range N) (fun i hi => ?_)
  change ⟪basis K i,A (band K C h (basis K i))⟫_ℂ = 0
  rw [hn i (le_of_not_gt (mt mem_range.mpr hi)),map_zero,inner_zero_right]

lemma bandTrace_sum (hh : 0 < h) {ι : Type} (S : Finset ι) (A : ι → Operators (Mass K)) :
    bandTrace K C h (∑ i ∈ S, A i) = ∑ i ∈ S, bandTrace K C h (A i) := by
  obtain ⟨N,hN⟩ := band_finite K C hh
  simp_rw [bandTrace_fin K C N hN,_root_.sum_apply,inner_sum]
  exact sum_comm

lemma bandTrace_U (t : ℝ) (h : ℝ) :
    bandTrace K C h (U K t) = ∑' j, kernel C t h (eigen K j) := by
  apply tsum_congr
  intro j
  change ⟪basis K j,U K t (band K C h (basis K j))⟫_ℂ = _
  rw [band_basis,map_smul,U_basis,smul_smul]
  have hi := inner_smul_right (basis K j) (basis K j) (bandCoeff K C h j * frequency K t j)
  rw [hi,
    inner_self_eq_norm_sq_to_K,(basis K).orthonormal.norm_eq_one]
  simp [bandCoeff,frequency,speed,kernel,Complex.real_smul]

theorem physical_trace {R : Body} (hn : 3 ≤ 6) (hR : Regular 6 R)
    (t h : ℝ) (x : space 6) :
    raw hn hR C t h x = bandTrace (OrbitFactor.body hn hR (h • x)) C h
      (U (OrbitFactor.body hn hR (h • x)) t) := by
  rw [bandTrace_U]
  rfl

end Polygon.Hexagon.Packet.Spectral
