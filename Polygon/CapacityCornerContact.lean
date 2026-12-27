import Polygon.CapacityCornerWedge

/-! Uniform parameters for all vertices, in the registration used
to compare the contact polygon and the inner body. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real Tangential Metric Contact Dirichlet OrbitMark

variable {n : ℕ} [NeZero n] {R : Body} {K : ℕ → Body}

def w (hn : 3 ≤ n) (hR : Regular n R) (A : Body) := (marked hn hR A).w
def b (hn : 3 ≤ n) (hR : Regular n R) (A : Body) := (marked hn hR A).offset
def v (hn : 3 ≤ n) (hR : Regular n R) (A : Body) := (marked hn hR A).vertices

def Registered (hn : 3 ≤ n) (hR : Regular n R) (A : Body) :=
  place (Q hn hR A) (optimal A R)

def Actual (hn : 3 ≤ n) (hR : Regular n R) (A : Body) (ρ : ℝ) : Prop :=
  Model (Registered hn hR A) (w hn hR A) (b hn hR A) (v hn hR A) ρ

theorem actual_limit (hn : 3 ≤ n) (hR : Regular n R) (h : Approaches K R)
    {ρ : ℝ} (hρ : 0 < ρ) (hm : Margin (normal n) (fun _ => apothem n) (vertex n) ρ) :
    (∀ i, Tendsto (fun k => v hn hR (K k) i) atTop (𝓝 (vertex n i))) ∧
    (∀ i, Tendsto (fun k => angle (w hn hR (K k)) i) atTop (𝓝 (CornerRate.normal i))) ∧
    (∀ i, Tendsto (fun k => exponent (w hn hR (K k)) i) atTop (𝓝 ((n:ℝ)/(n-2:ℝ)))) ∧
    ∀ᶠ k in atTop, Actual hn hR (K k) ρ := by
  let p := fun k => marked hn hR (K k)
  have hd : Tendsto (fun k => hausdorffDist (place (K k) (align (K k) R)).pts R.pts)
      atTop (𝓝 0) :=
    (show Tendsto _ _ _ from h).congr (fun k => (gap_attained (K k) R).choose_spec.symm)
  obtain ⟨hw,hz,hv,hf⟩ := convergence hn p hd
  have hb (i) : Tendsto (fun k => (p k).offset i) atTop (𝓝 (apothem n)) := by
    have hh := (hw i).inner (𝕜 := ℝ) (hz i)
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,normal_unit,one_pow,mul_one] at hh
    exact hh
  have ha (i) : Tendsto (fun k => angle (p k).w i) atTop (𝓝 (CornerRate.normal i)) := by
    simpa only [add_zero] using! (tilt_limit (hw i)).const_add (CornerRate.normal i)
  have he := exponent_limit hn hw
  refine ⟨hv,ha,he,?_⟩
  have ht : ∀ᶠ k in atTop, 2 * hausdorffDist (place (K k) (align (K k) R)).pts R.pts <
      apothem n := by
    have hh := hd.const_mul 2
    rw [mul_zero] at hh
    exact hh.eventually (gt_mem_nhds (geom hn).2.2.2)
  have hp : ∀ᶠ k in atTop, ∀ i, 0 < face (CornerRate.normal i) ((p k).w i) := by
    refine eventually_all.mpr fun i => ?_
    have hh := ((face (CornerRate.normal i)).continuous_of_finiteDimensional.tendsto _).comp (hw i)
    rw [base_face] at hh
    exact hh.eventually (lt_mem_nhds zero_lt_one)
  have hg : ∀ᶠ k in atTop, ∀ i, gap (p k).w i ∈ Ioo 0 π :=
    eventually_all.mpr fun i => (gap_limit hw i).eventually
      (isOpen_Ioo.mem_nhds (CornerRate.turn_mem hn))
  have h₄ : ∀ᶠ k in atTop, ∀ i, exponent (p k).w i ≤ 4 := by
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hu : (n:ℝ)/(n-2:ℝ) < 4 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    exact eventually_all.mpr fun i => ((he i).eventually (gt_mem_nhds hu)).mono fun _ h' => h'.le
  filter_upwards [hf,ht,hp,hg,h₄,margin_limit hw hv hb hm] with k hk ht' hp' hg' h₄' hm'
  have hu : ∀ i, ‖(p k).w i‖ = 1 := by
    intro i
    obtain ⟨d,hw',_⟩ := (p k).near ht' i
    rw [hw',d.unit]
  refine ⟨hn,hρ,hk.1,?_,hu,fun i => lift (hu i) (hp' i),hm',hg',h₄'⟩
  change (align (K k) R) '' (place ((p k).outer hn) (align (K k) R).symm).pts = _
  rw [place_cancel]
  exact hk.2.1

theorem actual_small (hn : 3 ≤ n) (hR : Regular n R) (h : Approaches K R) (j : ℕ) :
    ∃ d > 0, ∀ ρ ∈ Ioc (0:ℝ) d, ∀ᶠ k in atTop,
      Actual hn hR (K k) ρ ∧ eigen (Q hn hR (K k)) j * ρ^2 ≤ 1 ∧
        eigen (Q hn hR (K k)) 0 * ρ^2 ≤ 1 := by
  obtain ⟨r,hr,hm⟩ := regular_margin hn
  have hg (m : ℕ) : ∀ᶠ x in 𝓝[>] (0:ℝ), eigen R m * x^2 < 1 := by
    have ht : ContinuousAt (fun x : ℝ => eigen R m * x^2) 0 := by fun_prop
    exact ht.continuousWithinAt.eventually (gt_mem_nhds (by norm_num))
  have hx : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 r :=
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr))
  obtain ⟨d,⟨hd,h₁⟩,h₂,h₃⟩ := (hx.and ((hg j).and (hg 0))).exists
  have hd' : 0 < d := hd
  refine ⟨d,hd',?_⟩
  intro ρ hρ
  have hm' : Margin (normal n) (fun _ => apothem n) (vertex n) ρ := by
    intro i l hi hl
    exact lt_trans (add_lt_add_right (hρ.2.trans_lt h₁) _) (hm i l hi hl)
  have hl (m : ℕ) := Selection.spectral_continuity scaled_inclusion (Q_close hn hR h) m
  have hu (m : ℕ) (hh : eigen R m * d^2 < 1) :
      ∀ᶠ k in atTop, eigen (Q hn hR (K k)) m * ρ^2 ≤ 1 := by
    filter_upwards [((hl m).mul_const (d^2)).eventually (gt_mem_nhds hh)] with k hk
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1.le hρ.2 2)
      (eigen_pos (Q hn hR (K k)) m).le).trans hk.le
  exact (actual_limit hn hR h hρ.1 hm').2.2.2.and ((hu j h₂).and (hu 0 h₃))

end Polygon.Capacity.Corner
