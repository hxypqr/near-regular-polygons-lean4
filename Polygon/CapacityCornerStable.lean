import Polygon.CapacityCornerContact

/-! A single tail of the moving family works for all mode numbers.
The reference radius may then be reduced for each separate mode. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real Contact Tangential

variable {n : ℕ} [NeZero n] {R : Body} {K : ℕ → Body} {hn : 3 ≤ n} {hR : Regular n R}

def Stable (hn : 3 ≤ n) (hR : Regular n R) (K : ℕ → Body) : Prop :=
  ∃ d > 0, Margin (normal n) (fun _ => apothem n) (vertex n) d ∧
    ∀ k, Actual hn hR (K k) d

lemma Stable.subseq (h : Stable hn hR K) (ψ : ℕ → ℕ) : Stable hn hR (K ∘ ψ) := by
  obtain ⟨d,hd,hm,hk⟩ := h
  exact ⟨d,hd,hm,fun k => hk (ψ k)⟩

theorem stable_tail (hn : 3 ≤ n) (hR : Regular n R) (h : Approaches K R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Stable hn hR (K ∘ φ) := by
  obtain ⟨d,hd,hm⟩ := regular_margin hn
  obtain ⟨φ,hφ,hk⟩ := extraction_of_frequently_atTop
    (actual_limit hn hR h hd hm).2.2.2.frequently
  exact ⟨φ,hφ,d,hd,hm,hk⟩

lemma Margin.shrink {W V : Fin n → Plane} {B : Fin n → ℝ} {d ρ : ℝ}
    (h : Margin W B V d) (hρ : ρ ≤ d) : Margin W B V ρ :=
  fun i j h₁ h₂ => lt_of_le_of_lt (add_le_add_right hρ _) (h i j h₁ h₂)

lemma Actual.shrink {A : Body} {d ρ : ℝ} (h : Actual hn hR A d) (hρ : ρ ∈ Ioc 0 d) :
    Actual hn hR A ρ := by
  have m : Model _ _ _ _ _ := h
  exact ⟨hn,hρ.1,m.frame,m.region_eq,m.unit,m.normal_eq,m.margin.shrink hρ.2,m.valid,m.high⟩

lemma Stable.radius (h : Stable hn hR K) (hc : Approaches K R) (j : ℕ) :
    ∃ ρ ∈ Ioc (0:ℝ) 1, Margin (normal n) (fun _ => apothem n) (vertex n) ρ ∧
      ∀ k, Actual hn hR (K k) ρ ∧ eigen (Q hn hR (K k)) j * ρ^2 ≤ 1 ∧
        eigen (Q hn hR (K k)) 0 * ρ^2 ≤ 1 := by
  obtain ⟨d,hd,hm,hk⟩ := h
  have hg (m : ℕ) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, eigen (Q hn hR (K k)) m * t^2 ≤ 1 := by
    obtain ⟨D,hD⟩ := (Selection.spectral_continuity scaled_inclusion (Q_close hn hR hc) m).bddAbove_range
    have ht : ContinuousAt (fun x : ℝ => D * x^2) 0 := by fun_prop
    filter_upwards [ht.continuousWithinAt.eventually (gt_mem_nhds (show D*(0:ℝ)^2 < 1 by norm_num))]
      with t hh k
    exact (mul_le_mul_of_nonneg_right (hD (mem_range_self k)) (sq_nonneg t)).trans hh.le
  obtain ⟨ρ,hρ,h₁,h₂⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (min d 1) from Ioo_mem_nhdsGT (lt_min hd zero_lt_one)).and ((hg j).and (hg 0))).exists
  have hr := lt_min_iff.mp hρ.2
  exact ⟨ρ,⟨hρ.1,hr.2.le⟩,hm.shrink hr.1.le,fun k =>
    ⟨(hk k).shrink ⟨hρ.1,hr.1.le⟩,h₁ k,h₂ k⟩⟩

end Polygon.Capacity.Corner
