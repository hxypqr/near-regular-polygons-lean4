import Polygon.OrbitHexWaveConeTransport

/-! Ordinary smooth families with a fixed compact spatial support define
continuous families in Schwartz topology. This is verified directly
in every Schwartz seminorm, including arbitrary parameter spaces. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology
open scoped SchwartzMap ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type} [TopologicalSpace Y] {K : Set X}

theorem schwartz_continuous (a : Y → 𝓢(X, ℂ))
    (hK : IsCompact K) (hs : ∀ y, tsupport (a y) ⊆ K)
    (hc : ∀ n : ℕ, Continuous (fun z : Y × X => iteratedFDeriv ℝ n (a z.1) z.2)) :
    Continuous a := by
  rw [continuous_iff_continuousAt]
  intro y
  apply ((schwartz_withSeminorms ℝ X ℂ).tendsto_nhds a (a y)).mpr
  rintro ⟨k,n⟩ ε hε
  let P := fun (t : Y) (x : X) => ‖x‖ ^ k *
    ‖iteratedFDeriv ℝ n (a t) x - iteratedFDeriv ℝ n (a y) x‖ < ε/2
  have he : ∀ᶠ t in 𝓝 y, ∀ x ∈ K, P t x := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hd := (hc n).comp
      (show Continuous (fun z : Y × X => (y,z.2)) by fun_prop)
    have hu : ContinuousAt (fun w : Y × X => ‖w.2‖ ^ k *
        ‖iteratedFDeriv ℝ n (a w.1) w.2 - iteratedFDeriv ℝ n (a y) w.2‖) (y,x) :=
      ((continuous_snd.norm.pow k).mul ((hc n).sub hd).norm).continuousAt
    exact hu.eventually_lt (continuousAt_const (y := ε/2)) (by simpa using half_pos hε)
  filter_upwards [he] with t ht
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (a t - a y)
    (half_pos hε).le ?_) (half_lt_self hε)
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(a t) - ⇑(a y)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((a t).smooth n).contDiffAt ((a y).smooth n).contDiffAt]
  by_cases hx : x ∈ K
  · exact (ht x hx).le
  have hz (u : Y) : iteratedFDeriv ℝ n (a u) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs u (tsupport_iteratedFDeriv_subset n h)))
  rw [hz,hz,sub_zero,norm_zero,mul_zero]
  exact (half_pos hε).le

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem smooth_partial {f : Z → X → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (n : ℕ) : ContDiff ℝ ∞ (fun z : Z × X => iteratedFDeriv ℝ n (f z.1) z.2) := by
  induction n with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ X ℂ).symm.contDiff.comp hf
  | succ n ih =>
    have ha : ContDiff ℝ ∞ (Function.uncurry
        (fun z : Z × X => iteratedFDeriv ℝ n (f z.1))) :=
      ih.comp (show ContDiff ℝ ∞ (fun z : (Z × X) × X => (z.1.1,z.2)) by fun_prop)
    have he := ha.fderiv (show ContDiff ℝ ∞ (@Prod.snd Z X) from contDiff_snd)
      (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => X) ℂ).symm.contDiff.comp he

def smoothLift {f : Z → X → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hK : IsCompact K) (hs : ∀ z, tsupport (f z) ⊆ K) (z : Z) : 𝓢(X, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (hK.of_isClosed_subset (isClosed_tsupport _) (hs z))
    (hf.comp (contDiff_const.prodMk contDiff_id))

theorem smoothLift_continuous {f : Z → X → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hK : IsCompact K) (hs : ∀ z, tsupport (f z) ⊆ K) :
    Continuous (smoothLift hf hK hs) :=
  schwartz_continuous _ hK hs fun n => (smooth_partial hf n).continuous

end Polygon.Hexagon.Packet.Front
