import Polygon.SimpleBase

/-! Smooth local perturbations for the Rayleigh quotient. -/
noncomputable section
namespace Polygon.Strict.SimpleEnergy
open MeasureTheory Set Filter Topology Real
open scoped ContDiff Manifold

variable {u η : Plane → ℝ} {a : ℝ} {K : Body} {S : Set Plane}

lemma cutoff (hs : IsCompact S) (hi : S ⊆ interior K.pts) :
    ∃ η : Plane → ℝ, Trials.Smooth η ∧ tsupport η ⊆ interior K.pts ∧
      ∀ x ∈ S, η x = 1 ∧ fderiv ℝ η x = 0 := by
  obtain ⟨f,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ,Plane) (n := ⊤) (show IsClosed ((interior K.pts)ᶜ) from isOpen_interior.isClosed_compl)
    hs.isClosed (Set.disjoint_left.mpr fun x hx h => hx (hi h))
  have hf : tsupport (⇑f) ⊆ interior K.pts := by
    intro x hx
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (h₀.filter_mono (nhds_le_nhdsSet (show x ∈ (interior K.pts)ᶜ from hn)))) hx
  refine ⟨f,⟨contMDiff_iff_contDiff.mp f.contMDiff,
    K.compact.of_isClosed_subset (isClosed_tsupport _) (hf.trans interior_subset)⟩,hf,?_⟩
  intro x hx
  have he : (⇑f) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := h₁.filter_mono (nhds_le_nhdsSet hx)
  exact ⟨he.eq_of_nhds,he.fderiv_eq.trans (fderiv_const_apply _)⟩

def trial (u η : Plane → ℝ) (a : ℝ) (x : Plane) :=
  √((u x)^2 + a^2*(η x)^2 + a^4) - a^2

lemma support : tsupport (trial u η a) ⊆ tsupport u ∪ tsupport η := by
  refine closure_minimal ?_ ((isClosed_tsupport u).union (isClosed_tsupport η))
  intro x hx
  by_contra hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  apply hx
  rw [trial,image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂,
    show a^4 = (a^2)^2 by ring]
  simp [sqrt_sq (sq_nonneg a)]

lemma smooth (hu : Trials.Smooth u) (hη : Trials.Smooth η) (ha : 0 < a) :
    Trials.Smooth (trial u η a) := by
  have h : ContDiff ℝ ∞ (fun x => (u x)^2 + a^2*(η x)^2 + a^4) :=
    ((hu.cd.pow 2).add (contDiff_const.mul (hη.cd.pow 2))).add contDiff_const
  refine ⟨(h.sqrt (fun x => by positivity)).sub contDiff_const,?_⟩
  exact (hu.cp.union hη.cp).of_isClosed_subset (isClosed_tsupport _) support

lemma derivative (hu : Trials.Smooth u) (hη : Trials.Smooth η) (ha : 0 < a) (x : Plane) :
    fderiv ℝ (trial u η a) x =
      (√((u x)^2+a^2*(η x)^2+a^4))⁻¹ •
      (u x • fderiv ℝ u x + (a^2*η x) • fderiv ℝ η x) := by
  have h₁ := ((hu.cd.differentiable (by simp) x).hasFDerivAt.pow 2)
  have h₂ := ((hη.cd.differentiable (by simp) x).hasFDerivAt.pow 2).const_mul (a^2)
  have hd := ((((h₁.add h₂).add_const (a^4)).sqrt (by
    change (u x)^2 + a^2*(η x)^2 + a^4 ≠ 0
    positivity)).sub_const (a^2))
  refine hd.fderiv.trans ?_
  ext v
  simp only [Pi.add_apply,smul_apply,add_apply,
    smul_eq_mul,show 2-1 = (1:ℕ) by rfl,pow_one,two_smul]
  ring

end Polygon.Strict.SimpleEnergy
