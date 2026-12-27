import Polygon.OrbitGramSlide

/-! # First variations of all links are independent of the two longitudinal choices -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set Filter Topology Longitudinal OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}


lemma Located.slide_time (H : G.Located R) (i : Fin (k+1)) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, G.slide i w.1 w.2 0 = T i + w.2 - w.1 := by
  have hp : previous i + 1 = i := by rw [previous_sub,sub_add_cancel]
  by_cases hi : i ∈ G.cuts
  · let c := tip (e i+1)
    have ha : X i ≠ c := H.off i _
    have hb : X (previous i) ≠ c := H.off _ _
    have ht : dist (X (previous i)) c + dist (X i) c = T i := G.corner i hi
    filter_upwards [continuousAt_snd.eventually
      (eventually_ge_nhds (show -dist (X i) c < (0:ℝ) from neg_neg_of_pos (dist_pos.mpr ha))),
      continuousAt_fst.eventually (eventually_le_nhds (dist_pos.mpr hb))] with w hu hv
    rw [slide,Beam.pathLength,if_neg (not_not.mpr hi ∘ Finset.mem_compl.mp),
      entering,leaving,before,after,hp,if_pos hi,if_pos hi]
    change dist (X (previous i) + w.1 • unitDir (c-X (previous i))) c +
      dist (X i + w.2 • unitDir (X i-c)) c = _
    rw [radial_leave _ _ hb _ (sub_nonneg.mpr hv),radial_enter _ _ ha _ (by linarith)]
    linarith
  have hd := H.direct_time i hi
  have hx := H.ne_after (previous i)
  rw [after,hp,if_neg hi] at hx
  have ht : 0 < T i := (H.link i hi).forget.data.1
  have hm : Continuous (fun w : ℝ × ℝ => T i + w.2 - w.1) := by fun_prop
  filter_upwards [hm.continuousAt.eventually
    (eventually_ge_nhds (show 0 < T i + (0:ℝ×ℝ).2 - (0:ℝ×ℝ).1
      by simpa using ht))] with w hu
  rw [slide,Beam.pathLength,if_pos (Finset.mem_compl.mpr hi),
    entering,leaving,before,after,hp,if_neg hi,if_neg hi,← hd]
  exact direct_shift 0 _ _ _ hx _ _ (by rw [hd]; exact hu)

theorem Located.slide_variation (H : G.Located R) (hn : 3 ≤ n) (i : Fin (k+1)) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, HasFDerivAt (G.slide i w.1 w.2)
      (fderiv ℝ (G.slide i 0 0) 0) 0 := by
  let g := fun w : ℝ × ℝ => ((0:space n), X (previous i) + w.1 • G.leaving (previous i),
    X i + w.2 • G.entering i)
  have hg : Tendsto g (𝓝 0) (𝓝 (0,X (previous i),X i)) := by
    have ht : Continuous g := by unfold g; fun_prop
    simpa [g] using ht.continuousAt (x:=0) |>.tendsto
  have hu : ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      DifferentiableAt ℝ (G.slide i w.1 w.2) 0 ∧ G.slide i w.1 w.2 0 = T i + w.2 - w.1 := by
    filter_upwards [hg.eventually ((H.analytic_gap hn i).eventually (by simp)),H.slide_time i]
      with w hw he
    exact ⟨(hw.differentiableAt (by simp)).comp (0:space n) (f:=fun z => (z,(g w).2))
      (by fun_prop),he⟩
  have hp : Tendsto (fun w : ℝ × ℝ => (w.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuousAt_fst.prodMk continuousAt_const).tendsto
  obtain ⟨h₀,he₀⟩ := hu.self_of_nhds
  filter_upwards [hu,hp.eventually hu] with w hw hw'
  have h₁ := equal_derivative hw.1 hw'.1 (fun z => by
    refine (H.slide_dist i w.1 w.2 z).1.trans_eq ?_
    rw [hw.2,hw'.2]
    congr 1
    ring)
  have h₂ := equal_derivative hw'.1 h₀ (fun z => by
    refine (H.slide_dist i w.1 w.2 z).2.trans_eq ?_
    rw [hw'.2,he₀]
    simp)
  have hd := hw.1.hasFDerivAt
  rw [h₁,h₂] at hd
  exact hd

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

