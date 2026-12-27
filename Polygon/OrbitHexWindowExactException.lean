import Polygon.OrbitHexWindowExactWordEnd

/-! # Only finitely many boundary samples occur on physical orbits -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

namespace HexCurve
open Shear Shear.Billiard Ray

def faults (R : Body) (a : ℝ) (f : ℝ → Plane) :=
  {t | t ∈ Icc (0:ℝ) a ∧ f t ∉ interior R.pts}

variable {a b : ℝ} {f g : ℝ → Plane} {p q v : Plane} {w : List (Fin 6)}

lemma faults_line (hf : Ray.Flight R p v a) : (faults R a (line p v)).Finite := by
  refine (Set.finite_singleton a |>.insert (0:ℝ)).subset ?_
  rintro t ⟨⟨ht,ht'⟩,he⟩
  rcases ht.eq_or_lt with h|h
  · exact .inl h.symm
  rcases ht'.eq_or_lt with h'|h'
  · exact .inr h'
  exact (he (hf.inside _ ⟨h,h'⟩)).elim

lemma faults_glue (hf : (faults R a f).Finite) (hg : (faults R b g).Finite) :
    (faults R (a+b) (glue f g a)).Finite := by
  refine (hf.union (hg.image (fun x => x+a))).subset ?_
  rintro t ⟨⟨ht,ht'⟩,he⟩
  unfold glue at he
  split at he
  · exact .inl ⟨⟨ht,by assumption⟩,he⟩
  exact .inr ⟨t-a,⟨⟨by linarith,by linarith⟩,he⟩,sub_add_cancel t a⟩

lemma Recorded.finite (h : Recorded R q w p v a f) : (faults R a f).Finite := by
  induction w generalizing p v a f with
  | nil =>
    obtain ⟨h,_,rfl⟩ := h
    exact faults_line h
  | cons i w ih =>
    obtain ⟨s,g,h,_,hg,rfl⟩ := h
    simpa only [show s+(a-s)=a by ring] using faults_glue (faults_line h) (ih hg)

lemma Along.finite {D : Leg 6} (h : Along R D f) : (faults R (D.length 0) f).Finite := by
  obtain ⟨g,hg,rfl⟩ := h
  have hp : 0 < D.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr D.nonzero)
  refine (hg.finite.image (fun t => t*D.length 0)).subset ?_
  rintro t ⟨ht,he⟩
  exact ⟨t/D.length 0,⟨⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩,he⟩,
    div_mul_cancel₀ _ hp.ne'⟩

lemma Follows.finite {D : Circuit 6 3} (h : Follows R D L f) :
    (faults R L f).Finite := by
  obtain ⟨hl,⟨g,hg,rfl⟩,_⟩ := h
  rw [totalLength,Fin.sum_univ_three] at hl
  rw [←hl]
  exact faults_glue (faults_glue (hg 0).finite (hg 1).finite) (hg 2).finite

theorem Follows.finite_sample {D : Circuit 6 3} (h : Follows R D L f)
    (P : Subdivision hn hR L) (i : Fin (P.n+1)) :
    (faults R L (fun t => sample P f t i)).Finite := by
  let u := (i.val:ℝ)*P.t
  refine ((faults_glue h.finite h.finite).image (fun x => x-u)).subset ?_
  rintro t ⟨ht,he⟩
  have hs := sample_time P ht i
  exact ⟨t+u,⟨⟨hs.1,hs.2.trans (sub_le_self _ P.pos.le)⟩,he⟩,add_sub_cancel_right t u⟩

theorem Follows.open_samples {D : Circuit 6 3} (h : Follows R D L f)
    (P : Subdivision hn hR L) :
    ∀ᵐ t ∂volume.restrict (Icc 0 L), t ∈ Ioo (0:ℝ) L ∧
      ∀ i, sample P f t i ∈ interior R.pts := by
  have hm (i : Fin (P.n+1)) : ∀ᵐ t ∂volume, t ∉ faults R L (fun t => sample P f t i) :=
    ae_iff.mpr (by simpa using (h.finite_sample P i).measure_zero volume)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_all_iff.mpr hm,
    (show ∀ᵐ t : ℝ ∂volume, t ≠ 0 from by simp [ae_iff]),
    (show ∀ᵐ t : ℝ ∂volume, t ≠ L from by simp [ae_iff])] with t ht h₀ hL hu
  exact ⟨⟨hu.1.lt_of_ne (Ne.symm h₀),hu.2.lt_of_ne hL⟩,
    fun i => Classical.byContradiction fun he => ht i ⟨hu,he⟩⟩

end HexCurve
end Polygon.Transfer.NormalForm.Sectors

