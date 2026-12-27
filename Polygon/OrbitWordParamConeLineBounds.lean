import Polygon.OrbitWordParamConeLineClass

/-! # Closure under spatial differentiation and compact uniform bounds -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z}


variable {F G : Fam Z}

lemma diff_near {f : ℝ → ℂ} {t : ℝ} (h : ContDiffAt ℝ ∞ f t) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s :=
  ((h.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
    fun _ h => h.differentiableAt (by simp)

lemma Piece.along (H : Piece S F) : Piece S (Slice.along F) := by
  induction H with
  | fixed hf => exact Piece.fixed hf.slope
  | @mode W D p j hD hd hp hn =>
    refine Piece.localize ((Piece.fixed hD.slope.cast).mul
      (Piece.mode W (p:=p) (j+1) hD hd hp hn)) ?_
    intro h hh z hz t ht
    have he := hD.at_time hz ht
    filter_upwards [(he.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
      he.continuousAt.eventually (eventually_gt_nhds (hd z hz t ht))] with s hs hd'
    have h₁ := (mode_inner W hd' h (p z) j).differentiableAt (by simp)
    have h₂ := hs.differentiableAt (by simp)
    have hx := (h₁.hasDerivAt.scomp s h₂.hasDerivAt).deriv
    simp only [Slice.along,Mode,iteratedDeriv_succ,Pi.mul_apply]
    rw [Complex.real_smul] at hx
    exact hx
  | @add F G f g ih₁ ih₂ =>
    refine Piece.localize (ih₁.add ih₂) ?_
    intro h hh z hz t ht
    filter_upwards [diff_near (f.smooth hh hz ht), diff_near (g.smooth hh hz ht)]
      with s h₁ h₂ using deriv_add h₁ h₂
  | @mul F G f g ih₁ ih₂ =>
    refine Piece.localize ((ih₁.mul g).add (f.mul ih₂)) ?_
    intro h hh z hz t ht
    filter_upwards [diff_near (f.smooth hh hz ht), diff_near (g.smooth hh hz ht)]
      with s h₁ h₂ using deriv_mul h₁ h₂
  | localize _ he ih =>
    exact Piece.localize ih (fun h hh z hz t ht => (he h hh z hz t ht).deriv)

lemma compact_range {Y : Type} [TopologicalSpace Y] {V : Set Y} (hV : IsCompact V)
    {f : Y → ℝ} (hf : ContinuousOn f V) (hp : ∀ x ∈ V, 0 < f x) :
    ∃ a L : ℝ, 0 < a ∧ ∀ x ∈ V, f x ∈ Icc a L := by
  rcases V.eq_empty_or_nonempty with h|h
  · exact ⟨1,1,zero_lt_one,by simp [h]⟩
  obtain ⟨x,hx,hmin⟩ := hV.exists_isMinOn h hf
  obtain ⟨y,hy,hmax⟩ := hV.exists_isMaxOn h hf
  exact ⟨_,_,hp x hx,fun _ hz => ⟨hmin hz,hmax hz⟩⟩

lemma Piece.bound (H : Piece S F) (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ z ∈ S, ∀ t ∈ Icc (0:ℝ) 1, ‖F h z t‖ ≤ C := by
  induction H with
  | @fixed f hf =>
    have hc : ContinuousOn (Function.uncurry f) (S ×ˢ Icc 0 1) :=
      fun z hz => (hf _ hz).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn hc
    exact ⟨|C|,abs_nonneg _,fun _ _ z hz t ht => (hC (z,t) ⟨hz,ht⟩).trans (le_abs_self _)⟩
  | @mode W D p j hD hd hp hn =>
    have hc : ContinuousOn (Function.uncurry D) (S ×ˢ Icc 0 1) :=
      fun z hz => (hD _ hz).continuousAt.continuousWithinAt
    obtain ⟨a,L,ha,hl⟩ := compact_range (hS.prod isCompact_Icc) hc (fun _ h => hd _ h.1 _ h.2)
    obtain ⟨b,P,hb,hm⟩ := compact_range hS hp.abs (fun _ h => abs_pos.mpr (hn _ h))
    obtain ⟨C,hC,he⟩ := W.semi_symbol ha L hb P j 0
    refine ⟨C,hC,fun h hh z hz t ht => ?_⟩
    simpa only [iteratedDeriv_zero,Mode,Function.uncurry] using he h hh _ (hl (z,t) ⟨hz,ht⟩) (p z)
      (hm z hz).1 (hm z hz).2
  | add _ _ ih₁ ih₂ =>
    obtain ⟨A,hA,ha⟩ := ih₁
    obtain ⟨B,hB,hb⟩ := ih₂
    exact ⟨A+B,by positivity,fun h hh z hz t ht => (norm_add_le _ _).trans
      (add_le_add (ha h hh z hz t ht) (hb h hh z hz t ht))⟩
  | @mul F G _ _ ih₁ ih₂ =>
    obtain ⟨A,hA,ha⟩ := ih₁
    obtain ⟨B,hB,hb⟩ := ih₂
    refine ⟨A*B,by positivity,fun h hh z hz t ht => ?_⟩
    simp only [Pi.mul_apply,norm_mul]
    exact mul_le_mul (ha h hh z hz t ht) (hb h hh z hz t ht) (norm_nonneg _) hA
  | localize _ he ih =>
    obtain ⟨C,hC,hc⟩ := ih
    refine ⟨C,hC,fun h hh z hz t ht => ?_⟩
    rw [(he h hh z hz t ht).eq_of_nhds]
    exact hc h hh z hz t ht

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
