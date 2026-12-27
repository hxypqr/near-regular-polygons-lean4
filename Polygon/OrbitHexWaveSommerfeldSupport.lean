import Polygon.OrbitHexWaveSommerfeldShort

/-! Every nonzero local trace comes from a closed chain of reachable
masks. In particular the zero-time edge requires intersecting supports. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Tail Transfer OrbitMark OrbitFactor Window
open scoped Classical

variable {C D : Cutoff} {K : Body} {p : space 6} {h t δ : ℝ} {A : Layout} {n : ℕ}

def Layout.live (A : Layout) (t : ℝ) (n : ℕ) : Finset (Fin (n+1) → Fin A.count) :=
  Finset.univ.filter (cyclic (fun i j => Reach (A.m i) (A.m j) |t|)
    (fun i j => Reach (A.m i) (A.m j) 0) n)

theorem Realizes.live (H : Realizes A K p δ t)
    (ht : ∀ i j, ¬ Gap (A.m i) (A.m j) (|t|+δ) → Reach (A.m i) (A.m j) |t|)
    (hz : ∀ i j, ¬ Gap (A.m i) (A.m j) (|0|+δ) → Reach (A.m i) (A.m j) 0)
    (hc : Away C) (hd : Away D) (hn : 4 ≤ n)
    {M : ℝ} (hm : Budget M (fun i => ‖coeff K hd h δ t i‖^4))
    {ι : Type} (b : HilbertBasis ι ℂ Ambient) {w : Fin (n+1) → Fin A.count}
    (hne : spatialTrace b (A.word p hc hd h δ t n w) ≠ 0) : w ∈ A.live t n := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hr
  subst n
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,trace_cyclic
    (T:=A.patch p hd h δ t) (Z:=A.patch p hc h δ 0) (H.patch_pair hd hm)
    ?_ ?_ ?_ b r w hne⟩
  · intro i j hne'
    apply ht
    intro hg
    rw [H.1 hd h,H.1 hd h] at hne'
    exact hne' (hg.padded K hd le_rfl _)
  · intro i j hne'
    apply hz
    intro hg
    rw [H.1 hd h,H.2 hc h] at hne'
    exact hne' (hg.padded K hc le_rfl _)
  · intro i j hne'
    apply ht
    intro hg
    rw [H.2 hc h,H.1 hd h] at hne'
    exact hne' (hg.padded K hd le_rfl _)

theorem Realizes.live_trace (H : Realizes A K p δ t)
    (ht : ∀ i j, ¬ Gap (A.m i) (A.m j) (|t|+δ) → Reach (A.m i) (A.m j) |t|)
    (hz : ∀ i j, ¬ Gap (A.m i) (A.m j) (|0|+δ) → Reach (A.m i) (A.m j) 0)
    (hA : ∀ x ∈ interior K.pts, ∑ i, (A.m i).f x = 1)
    (hh : 0 < h) (hδ : 0 < δ) (hc : Away C) (hd : Away D) (hn : 4 ≤ n)
    {M : ℝ} (hm : Budget (M/h^2) (fun i => ‖coeff K hd h δ t i‖^4))
    {ι : Type} (b : HilbertBasis ι ℂ Ambient) :
    (∑ w ∈ A.live t n, spatialTrace b (A.word p hc hd h δ t n w)) =
      Strict.trace (basis K) (travel K hd h δ t ^ n * travel K hc h δ 0) := by
  have hw := H.word_bound hc hd hn hm
  have he : ∑ w ∈ A.live t n, spatialTrace b (A.word p hc hd h δ t n w) =
      ∑ w, spatialTrace b (A.word p hc hd h δ t n w) := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun w _ hw' => ?_)
    exact not_ne_iff.mp (fun hne => hw' (H.live ht hz hc hd hn hm b hne))
  rw [he]
  have h₁ : ∑ i, A.patch p hd h δ t i = padded K (travel K hd h δ t) :=
    (Finset.sum_congr rfl (fun i _ => H.1 hd h i)).trans (padded_resolve A.m hA _).symm
  have h₂ : ∑ i, A.patch p hc h δ 0 i = padded K (travel K hc h δ 0) :=
    (Finset.sum_congr rfl (fun i _ => H.2 hc h i)).trans (padded_resolve A.m hA _).symm
  have hu := trace_sum (T:=A.patch p hd h δ t) (Z:=A.patch p hc h δ 0) b n hw
  rw [h₁,h₂,padded_iterate] at hu
  refine hu.symm.trans ?_
  have ha := Window.diagonal K hc h δ 0
  have hb := Window.power K hd h δ t n
  rw [Window.trace_eq ha hb]
  refine (spatial_sum b ?_ (product_sum ha (absolute hd K hh hδ t hn)).norm).tsum_eq
  intro i
  change (travel K hd h δ t ^ n) (travel K hc h δ 0 (basis K i)) = _
  rw [ha,map_smul,hb,smul_smul]

end Polygon.Hexagon.Packet.Spectral.Charts

