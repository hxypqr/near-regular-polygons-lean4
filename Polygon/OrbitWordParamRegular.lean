import Polygon.OrbitWordParamForward
import Polygon.OrbitWordParamCycle

/-! # Joint regularity of the concrete anchored coordinates in lengths, cuts, and frequency -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
open Hexagon.Packet.Quadratic (coeff_pos)

abbrev Config (m : ℕ) := Arms m × Arms m × ℝ

def forward (c : Config m) := transform (scales c.1 c.2.1 c.2.2)

def admissible (z : Config m × V m) : Prop :=
  (∀ i, cuts z.1.2.1 z.2 i ∈ Set.Ioo (0:ℝ) (z.1.1 i)) ∧
  (∀ i, 0 < frequency z.1.2.2 z.2 i)

lemma joint_cuts (i : Fin (m+1)) :
    ContDiff ℝ ∞ (fun z : Config m × V m => cuts z.1.2.1 z.2 i) :=
  (show ContDiff ℝ ∞ (fun z : Config m × V m => z.1.2.1 i) by fun_prop).add
    ((left_smooth i).comp contDiff_snd)

lemma joint_frequency (i : Fin (m+1)) :
    ContDiff ℝ ∞ (fun z : Config m × V m => frequency z.1.2.2 z.2 i) := by
  cases i using Fin.cases <;> simp [frequency] <;> fun_prop

lemma joint_coeff {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {x : X} (hp : 0 < f x) :
    ContDiffAt ℝ ∞ (fun y => Hexagon.Packet.Quadratic.coeff (f y) (g y)) x := by
  have ha : 0 < f x ^ 2 + g x ^ 2 := by positivity
  exact ((((hf.pow 2).add (hg.pow 2)).contDiffAt.sqrt ha.ne').add hf.contDiffAt).inv
    (by dsimp; positivity)

lemma joint_scale {z : Config m × V m} (hz : admissible z) (i : Fin (m+1)) :
    ContDiffAt ℝ ∞ (fun w : Config m × V m => scales w.1.1 w.1.2.1 w.1.2.2 i w.2) z := by
  have hh : ContDiff ℝ ∞ (fun w : Config m × V m => heights w.2 i) :=
    (heights_smooth i).comp contDiff_snd
  have hl : ContDiff ℝ ∞ (fun w : Config m × V m => w.1.1 i) := by fun_prop
  have ha := joint_coeff (joint_cuts i) hh (x:=z) (hz.1 i).1
  have hb := joint_coeff (hl.sub (joint_cuts i)) hh (x:=z) (sub_pos.mpr (hz.1 i).2)
  apply (contDiffAt_const.mul ((((joint_frequency i).contDiffAt).mul ha).add
    (((joint_frequency (i+1)).contDiffAt).mul hb))).sqrt
  have ha' := coeff_pos (hz.1 i).1 (heights z.2 i)
  have hb' := coeff_pos (sub_pos.mpr (hz.1 i).2) (heights z.2 i)
  have hp := hz.2 i
  have hp' := hz.2 (i+1)
  positivity

lemma joint_forward {z : Config m × V m} (hz : admissible z) :
    ContDiffAt ℝ ∞ (Function.uncurry forward) z := by
  rw [contDiffAt_pi]
  intro i
  have hev (k : I m) : ContDiffAt ℝ ∞ (fun x : Config m × V m => x.2 k) z := by fun_prop
  have hd (k : Fin m) : ContDiffAt ℝ ∞ (fun x : Config m × V m => delta x.2 k) z :=
    (hev (.inr (.inl k))).sub ((left_smooth k.castSucc).comp contDiff_snd).contDiffAt
  rcases i with i|(i|i)
  · exact (hev (.inl i)).mul (joint_scale hz i)
  · exact ((hd i).add (hev (.inr (.inr i)))).div_const _
  · exact ((hd i).sub (hev (.inr (.inr i)))).div_const _

theorem forward_regular {l s : Arms m} {p : ℝ}
    (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p) :
    ∀ᶠ z in 𝓝 (((l,s,p),0) : Config m × V m),
      ContDiffAt ℝ ∞ (Function.uncurry forward) z ∧ (fderiv ℝ (forward z.1) z.2).det ≠ 0 := by
  have he : ∀ᶠ z in 𝓝 (((l,s,p),0) : Config m × V m), admissible z := by
    apply Eventually.and
    · apply eventually_all.mpr
      intro i
      have ha := (joint_cuts i).continuous.continuousAt (x := (((l,s,p),0) : Config m × V m))
      have hb : ContinuousAt (fun z : Config m × V m => z.1.1 i) ((l,s,p),0) := by fun_prop
      exact (continuousAt_const.eventually_lt ha (by simpa only [cuts_zero] using (hs i).1)).and
        (ha.eventually_lt hb (by simpa only [cuts_zero] using (hs i).2))
    · apply eventually_all.mpr
      intro i
      exact (joint_frequency i).continuous.continuousAt.eventually
        (lt_mem_nhds (by simpa only [frequency_zero] using hp))
  have h₀ : (fderiv ℝ (forward (l,s,p)) 0).det ≠ 0 := by
    rw [← abs_pos,forward,transform_det (scales_smooth hs hp),abs_pos]
    exact (prod_pos fun i _ => scales_positive hs hp i).ne'
  have hdet := (smooth_det (smooth_partial (joint_forward he.self_of_nhds))).continuousAt
  filter_upwards [he,hdet.eventually (isOpen_ne.mem_nhds h₀)] with z hz hd
  exact ⟨joint_forward hz,hd⟩

end Polygon.Transfer.NormalForm
