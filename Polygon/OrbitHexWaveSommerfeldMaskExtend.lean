import Polygon.OrbitHexWaveSommerfeldMaskJets

/-! Extend the angular coordinate smoothly through both side walls.
The extension agrees on the whole physical annulus, even when a
packet of radius sqrt(h) meets a side. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Hexagon.Packet Hexagon.Packet.Spectral
open Annulus Shear.Billiard.Angular CutOrder
open scoped ContDiff InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N] {A : Layout N} {z : space N} {e : Fin N}
    {B a : ℝ} {D : ℕ → ℝ} {u : FilterMask} {K : Body}

namespace Annulus
open scoped Manifold
open Metric

structure BranchExtension (r R : ℝ) where
  f : Plane → ℝ
  smooth : ContDiff ℝ ∞ f
  support : HasCompactSupport f
  agrees : ∀ x : Plane, x 0 ≤ 0 → r ≤ ‖x‖ → ‖x‖ ≤ R → f x = branch x

variable {r R : ℝ}

theorem extend_branch (hr : 0 < r) (R : ℝ) : Nonempty (BranchExtension r R) := by
  let U := closedBall (0:Plane) R ∩ {x : Plane | x 0 ≤ 0} ∩ {x : Plane | r ≤ ‖x‖}
  have hU : IsClosed U := (isClosed_closedBall.inter (isClosed_le (by fun_prop)
    continuous_const)).inter (isClosed_le continuous_const continuous_norm)
  let V := polarDomain ∩ ball (0:Plane) (R+1)
  have hV : IsOpen V := open_polar.inter isOpen_ball
  have hd : Disjoint Vᶜ U := by
    refine disjoint_right.mpr fun x hx hh => hh ⟨?_,?_⟩
    · exact lt_of_le_of_lt hx.1.2 (hr.trans_le hx.2)
    exact mem_ball.mpr ((mem_closedBall.mp hx.1.1).trans_lt (lt_add_one _))
  obtain ⟨f,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Plane)
    (n:=⊤) hV.isClosed_compl hU hd
  have hf : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp f.contMDiff
  refine ⟨⟨fun x => f x * branch x,?_,?_,?_⟩⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ V
    · exact hf.contDiffAt.mul (branch_smooth hx.1)
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h₀.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy,zero_mul]
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:Plane) (R+1)) ?_
    intro x hx
    by_contra h
    have he := h₀.self_of_nhdsSet x
      (show x ∈ Vᶜ from fun hh => h (ball_subset_closedBall hh.2))
    exact hx (by dsimp only; rw [he,zero_mul])
  intro x hx hx' hx''
  have he := h₁.self_of_nhdsSet x ⟨⟨by simpa using hx'',hx⟩,hx'⟩
  exact congrArg (fun c => c*branch x) he |>.trans (one_mul _)

theorem BranchExtension.derivatives (b : BranchExtension r R) (k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ x : Plane,
      ‖iteratedFDeriv ℝ l b.f x‖ ≤ D^l := by
  choose C hC using fun j : Fin (k+1) =>
    (b.support.iteratedFDeriv j.val).exists_bound_of_continuous
      (b.smooth.continuous_iteratedFDeriv (m:=j.val) (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  have h₁ := le_max_left (1:ℝ) B
  refine ⟨_,h₁,fun l hl hk x => ?_⟩
  let i : Fin (k+1) := ⟨l,Nat.lt_succ_of_le hk⟩
  exact (hC i x).trans (((hB (Set.mem_range_self i)).trans (le_max_right 1 B)).trans
    (by simpa using pow_le_pow_right₀ h₁ hl))

def BranchExtension.lift (b : BranchExtension r R) (z : space N) (e : Fin N) (f : ℝ → ℝ) :
    Plane → ℂ :=
  Complex.ofRealLI ∘ ((f ∘ b.f) ∘ centerFrame z e)

lemma BranchExtension.lift_smooth (b : BranchExtension r R) (z : space N) (e : Fin N)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (b.lift z e f) :=
  Complex.ofRealLI.toContinuousLinearMap.contDiff.comp
    ((hf.comp b.smooth).comp (frame_smooth z e))

theorem BranchExtension.lift_bound (b : BranchExtension r R) (D : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ f, Hexagon.Packet.Strict.Uniform a D f →
      ∀ (z : space N) (e : Fin N) (x : Plane),
        ‖iteratedFDeriv ℝ k (b.lift z e f) x‖ ≤ C*(a⁻¹)^k := by
  obtain ⟨M,hM,hm⟩ := b.derivatives k
  have hM' := zero_lt_one.trans_le hM
  refine ⟨k.factorial * |D k| * M^k,by positivity,fun a ha f hu z e x => ?_⟩
  have hD := hu.large k
  have hn : (k:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [lift,Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    (((hu.smooth.comp b.smooth).comp (frame_smooth z e)).contDiffAt) hn,frame_norm]
  refine (norm_iteratedFDeriv_comp_le hu.smooth b.smooth hn _
    (C:=D k*(a⁻¹)^k) (D:=M) ?_ (fun j hj hj' => hm j hj hj' _)).trans (le_of_eq ?_)
  · intro j hj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hu.jets k j hj _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_inv₀ ha.1 |>.mpr ha.2) hj)
        (zero_le_one.trans hD))
  rw [abs_of_nonneg (zero_le_one.trans hD)]
  ring

end Annulus
end Polygon.Transfer.NormalForm.Sectors

