import Polygon.OrbitSpatialExactRays

/-! # Exact longitudinal length change, with the two charts kept separate at a seam -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
namespace CornerPlan

private theorem single_length {p q x y : Plane} {m : ℕ} {t : ℝ}
    (h : StationaryArc (0:space n) R p x y q m t) : 0 < m ∧ (m = 1 → dist x p = t) := by
  induction h with
  | direct => exact ⟨Nat.one_pos,fun _ => rfl⟩
  | join _ _ _ _ _ ih ih' => exact ⟨by omega,fun hm => by omega⟩

theorem Located.direct_time (H : G.Located R) (i : Fin (k+1)) (hi : i ∉ G.cuts) :
    dist (Path.iso 0 (developments e G.image i) (X i)) (X (previous i)) = T i := by
  have he := (single_length (H.link i hi).forget).2 rfl
  rw [after,sub_add_cancel,if_neg hi] at he
  rwa [previous_sub]

def arriveAt (G : CornerPlan e T X) (u : Fin (k+1) → ℝ) (i : Fin (k+1)) :=
  X i + u i • G.entering i

def leaveAt (G : CornerPlan e T X) (u : Fin (k+1) → ℝ) (i : Fin (k+1)) :=
  X i + u i • G.leaving i

theorem Located.length_shift (H : G.Located R) :
    ∀ᶠ u : Fin (k+1) → ℝ in 𝓝 0, ∀ i,
      Beam.pathLength (beams e T X) G.cutsᶜ 0 G.image i (G.leaveAt u (previous i))
        (G.arriveAt u i) = T i + u i - u (previous i) := by
  refine eventually_all.mpr fun i => ?_
  have hp : previous i + 1 = i := by rw [previous_sub,sub_add_cancel]
  by_cases hi : i ∈ G.cuts
  · let c := tip (e i+1)
    have ha : X i ≠ c := H.off i _
    have hb : X (previous i) ≠ c := H.off _ _
    have ht : dist (X (previous i)) c + dist (X i) c = T i := G.corner i hi
    filter_upwards [(continuous_apply i).continuousAt.eventually
      (eventually_ge_nhds (show -dist (X i) c < (0:Fin (k+1) → ℝ) i from
        neg_neg_of_pos (dist_pos.mpr ha))),
      (continuous_apply (previous i)).continuousAt.eventually
      (eventually_le_nhds (show (0:Fin (k+1) → ℝ) (previous i) < dist (X (previous i)) c
        from dist_pos.mpr hb))] with u hu hv
    rw [Beam.pathLength,if_neg (not_not.mpr hi ∘ Finset.mem_compl.mp),arriveAt,leaveAt,
      entering,leaving,before,after,hp,if_pos hi,if_pos hi]
    change dist (X (previous i) + u (previous i) • unitDir (c-X (previous i))) c +
      dist (X i + u i • unitDir (X i-c)) c = _
    rw [radial_leave _ _ hb _ (sub_nonneg.mpr hv),radial_enter _ _ ha _ (by linarith)]
    linarith
  have hd := H.direct_time i hi
  have hx := H.ne_after (previous i)
  rw [after,hp,if_neg hi] at hx
  have ht : 0 < T i := (H.link i hi).forget.data.1
  have hm : Continuous (fun u : Fin (k+1) → ℝ => T i + u i - u (previous i)) := by fun_prop
  filter_upwards [hm.continuousAt.eventually
    (eventually_ge_nhds (show 0 < T i + (0:Fin (k+1) → ℝ) i - (0:Fin (k+1) → ℝ) (previous i)
      by simpa using ht))] with u hu
  rw [Beam.pathLength,if_pos (Finset.mem_compl.mpr hi),arriveAt,leaveAt,
    entering,leaving,before,after,hp,if_neg hi,if_neg hi,← hd]
  exact direct_shift 0 _ _ _ hx _ _ (by rw [hd]; exact hu)

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors
