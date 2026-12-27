import Polygon.OrbitRouteSparse

/-! # A fixed local sector and radial invariance of the integration domain

The bound uses the shortest visit estimate for nonincident edges.
If another wall cut this sector within the indicated radius, its
first contact along the ray would contradict that estimate. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.NearTable
open Real Set Filter Topology OrbitMark OrbitFactor
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n} {p : Plane}

theorem radial_iff (H : NearTable z K) (hp : dist p (point (i+1) z) < 3/4) :
    p ∈ interior K.pts ↔ face z i p < 1 ∧ face z (i+1) p < 1 := by
  refine ⟨fun h => ⟨(H.strict p).mp h i,(H.strict p).mp h (i+1)⟩,?_⟩
  intro hw
  by_contra hn
  let v := point (i+1) z
  let A := Finset.univ.filter (fun j => 1 ≤ face z j p)
  have ha : A.Nonempty := by
    rw [H.strict] at hn
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have hJ (j : Fin n) (hj : j ∈ A) :
      i+1 ≠ j ∧ i+1 ≠ j+1 ∧ face z j v < 1 ∧ 1 ≤ face z j p := by
    have he := (Finset.mem_filter.mp hj).2
    have h₁ : i+1 ≠ j := fun h => hw.2.not_ge (h.symm ▸ he)
    have h₂ : i+1 ≠ j+1 := fun h => hw.1.not_ge ((add_right_cancel h).symm ▸ he)
    exact ⟨h₁,h₂,H.oriented.off j (i+1) h₁ h₂,he⟩
  let t (j : Fin n) := (1-face z j v)/(face z j p-face z j v)
  obtain ⟨l,hl,hmin⟩ := Finset.exists_min_image A t ha
  obtain ⟨h₁,h₂,hv,hw⟩ := hJ l hl
  have hpos : 0 < face z l p - face z l v := by linarith
  have ht : 0 < t l := div_pos (sub_pos.mpr hv) hpos
  have hu : t l ≤ 1 := (div_le_one hpos).mpr (by linarith)
  let y := v + t l • (p-v)
  have hy (j) : face z j y = face z j v + t l*(face z j p-face z j v) := by
    simp only [y,map_add,map_smul,map_sub,smul_eq_mul]
  have hm : y ∈ K.pts := by
    apply (H.inside _).mpr
    intro j
    rw [hy]
    by_cases hj : j ∈ A
    · obtain ⟨_,_,hv',hp'⟩ := hJ j hj
      have hh := (le_div_iff₀ (show 0 < face z j p-face z j v by linarith)).mp (hmin j hj)
      linarith
    have hh : face z j p ≤ 1 := le_of_not_ge fun h =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hv' : face z j v ≤ 1 := H.bound _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv'),
      mul_nonneg ht.le (sub_nonneg.mpr hh)]
  have he : face z l y = 1 := by
    rw [hy]
    unfold t
    rw [div_mul_cancel₀ _ hpos.ne']
    ring
  have hd : dist v y < 3/4 := by
    rw [show y = v + t l • (p-v) from rfl,dist_self_add_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht,←dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hu).trans_lt hp
  apply hd.not_ge
  rcases H.active hm he with h|h|h
  · rw [h]; exact H.corners h₁
  · rw [h]; exact H.corners h₂
  exact H.vertex_gap h h₁ h₂

theorem radial_scale (H : NearTable z K) (hp : dist p (point (i+1) z) < 3/4)
    {s : ℝ} (hs : 0 < s) (hu : s * dist p (point (i+1) z) < 3/4) :
    point (i+1) z + s • (p-point (i+1) z) ∈ interior K.pts ↔ p ∈ interior K.pts := by
  have hy : dist (point (i+1) z + s • (p-point (i+1) z)) (point (i+1) z) < 3/4 := by
    rwa [dist_comm,dist_self_add_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos hs,←dist_eq_norm]
  have he (j : Fin n) (hj : face z j (point (i+1) z) = 1) :
      face z j (point (i+1) z + s • (p-point (i+1) z)) < 1 ↔ face z j p < 1 := by
    rw [map_add,map_smul,map_sub,hj,smul_eq_mul,add_lt_iff_neg_left,
      mul_neg_iff]
    simp [hs,hs.not_gt]
  rw [H.radial_iff hy,H.radial_iff hp,he i (H.ends i).2,he (i+1) (H.ends (i+1)).1]

end Polygon.Transfer.Shear.Billiard.NearTable
