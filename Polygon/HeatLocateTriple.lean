import Polygon.HeatLocateTwo

/-! # Three extra times beside any fixed pair

The compactness pair already belongs to the local experiment. We only
need to test the exact fibre of the reference before passing to noisy
observations. The scales are chosen after the local radius is fixed. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology Real Set Metric OrbitMark
variable {K W R : Body} {s r a b d : ℝ}

def ThreeLimit (R : Body) : Prop :=
  ∀ {P : ℕ → Body} {K : Body} {s : ℕ → ℝ},
    Tendsto (fun i => hausdorffDist (P i).pts K.pts) atTop (𝓝 0) →
    Tendsto s atTop (𝓝[>] 0) →
    (∀ i, scaled (P i) (s i) = scaled R (s i) ∧
      scaled (P i) (s i^2) = scaled R (s i^2) ∧
      scaled (P i) (s i^3) = scaled R (s i^3)) → Congruent K R

private theorem aligned_trace (K W : Body) : scaled (aligned K W) = scaled K := by
  have e := OrbitFactor.eigen_congr (P:=K) (Q:=aligned K W) ⟨optimal K W,rfl⟩
  funext t
  simp only [scaled,U,heat,e]

theorem ThreeLimit.nodes (H : ThreeLimit R) (ha : 0 < a) (hab : a < b)
    (hr : 0 < r) (hd : 0 < d) :
    ∃ s : ℝ, 0 < s ∧ s < d ∧ ∀ K : Body, heat K a = heat R a → heat K b = heat R b →
      scaled K s = scaled R s → scaled K (s^2) = scaled R (s^2) →
      scaled K (s^3) = scaled R (s^3) → gap K R < r := by
  by_contra! h
  let s (i : ℕ) := min (step i) (d/2)
  have hs (i : ℕ) : 0 < s i := lt_min (step_pos i) (half_pos hd)
  have ht : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun i => (hs i).le) (fun _ => min_le_left _ _) step_lim,
      Eventually.of_forall hs⟩
  choose P hp hq h₁ h₂ h₃ hfar using fun i : ℕ =>
    h (s i) (hs i) ((min_le_right _ _).trans_lt (half_lt_self hd))
  have hp' : Tendsto (fun i => heat (P i) a) atTop (𝓝 (heat R a)) :=
    tendsto_const_nhds.congr (fun i => (hp i).symm)
  have hq' : Tendsto (fun i => heat (P i) b) atTop (𝓝 (heat R b)) :=
    tendsto_const_nhds.congr (fun i => (hq i).symm)
  obtain ⟨W,φ,hφ,hw⟩ := pair_selection ha hab hp' hq'
  have hlim : Tendsto (fun i => hausdorffDist (aligned (P (φ i)) W).pts W.pts)
      atTop (𝓝 0) := by simp only [optimal_dist]; exact hw
  have he : Congruent W R := by
    refine H (P:=fun i => aligned (P (φ i)) W) hlim (ht.comp hφ.tendsto_atTop) ?_
    intro i
    rw [aligned_trace]
    exact ⟨h₁ _,h₂ _,h₃ _⟩
  unfold Approaches at hw
  obtain ⟨k,hk⟩ := (hw.eventually (gt_mem_nhds hr)).exists
  exact (hfar (φ k)).not_gt ((gap_congr_right _ he).trans_lt hk)

private def times (s : ℝ) : Fin 3 → ℝ := ![(s^3)^2/2,(s^2)^2/2,s^2/2]

private theorem ordered (hs : 0 < s) (hu : s < 1) : StrictMono (times s) := by
  have h₁ : s^2 < s := by nlinarith
  have h₂ : s^3 < s^2 := by rw [pow_succ]; exact mul_lt_of_lt_one_right (by positivity) hu
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change (s^3)^2/2 < (s^2)^2/2
    gcongr
  · change (s^2)^2/2 < s^2/2
    gcongr

theorem ThreeLimit.append (H : ThreeLimit R) {m : ℕ} {u : Fin m → ℝ}
    (hi : Function.Injective u) (ht : ∀ i, u i ∈ Ioo 0 b)
    {i j : Fin m} (hij : u i < u j) (hr : 0 < r) :
    ∃ v : Fin (m+3) → ℝ, Function.Injective v ∧ (∀ l, v l ∈ Ioo 0 b) ∧
      (∀ l, u l ∈ range v) ∧
      ∀ K : Body, (∀ l, heat K (v l) = heat R (v l)) → gap K R < r := by
  haveI : Nonempty (Fin m) := ⟨i⟩
  obtain ⟨k,hk⟩ := Finite.exists_min u
  obtain ⟨s,hs,hs',he⟩ := H.nodes (ht i).1 hij hr (lt_min zero_lt_one (ht k).1)
  obtain ⟨hs₁,hsk⟩ := lt_min_iff.mp hs'
  have hm := ordered hs hs₁
  have hmem (l : Fin 3) : times s l ∈ Ioo 0 (u k) := by
    have hpos : 0 < times s 0 := by change 0 < (s^3)^2/2; positivity
    have hlt : times s 2 < u k := by change s^2/2 < u k; nlinarith
    exact ⟨hpos.trans_le (hm.monotone (Fin.zero_le _)),
      (hm.monotone (by omega : l ≤ 2)).trans_lt hlt⟩
  refine ⟨Fin.append u (times s),Fin.append_injective_iff.mpr
    ⟨hi,hm.injective,fun l t => ((hmem t).2.trans_le (hk l)).ne'⟩,?_,
    fun l => ⟨_,Fin.append_left _ _ l⟩,?_⟩
  · intro l
    refine Fin.addCases ?_ ?_ l
    · intro t
      rw [Fin.append_left]
      exact ht t
    · intro t
      rw [Fin.append_right]
      exact ⟨(hmem t).1,(hmem t).2.trans (ht k).2⟩
  intro K hx
  have hu (l : Fin m) : heat K (u l) = heat R (u l) := by
    simpa only [Fin.append_left] using hx (Fin.castAdd 3 l)
  have hv (l : Fin 3) : heat K (times s l) = heat R (times s l) := by
    simpa only [Fin.append_right] using hx (Fin.natAdd m l)
  apply he K (hu i) (hu j)
  · exact congrArg (fun z => 4*π*(s^2/2)*z) (hv 2)
  · exact congrArg (fun z => 4*π*((s^2)^2/2)*z) (hv 1)
  · exact congrArg (fun z => 4*π*((s^3)^2/2)*z) (hv 0)

end Polygon.HeatSample
