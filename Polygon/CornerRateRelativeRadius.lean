import Polygon.CornerRateFinite

/-! The terminal time of relative erosions. Throughout this argument
the template may be any convex figure of positive area containing zero. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {K : Body} {H : Set Plane} {s : ℝ}

lemma empty_interior_area (hH : Convex ℝ H) (hi : ¬ (interior H).Nonempty) :
    volume.real H = 0 := by
  have hs : H ⊆ frontier H := fun x hx => ⟨subset_closure hx,fun he => hi ⟨x,he⟩⟩
  rw [Measure.real,measure_mono_null hs (hH.addHaar_frontier volume),ENNReal.toReal_zero]

lemma shift_area (H : Set Plane) (v : Plane) :
    volume.real ((fun y => y+v) '' H) = volume.real H := by
  rw [Measure.real,image_add_right,measure_preimage_add_right,Measure.real]

lemma erosion_area_le (hs : 0 ≤ s) (he : (erode K.pts s H).Nonempty) :
    s^2 * volume.real H ≤ area K := by
  obtain ⟨v,hv⟩ := he
  rw [← scale_area hs,← shift_area _ v]
  refine measureReal_mono ?_ K.compact.measure_ne_top
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hx
  change s • y + v ∈ K.pts
  rw [add_comm]
  exact hv y hy

lemma longer_erosion (hH : Figure H) (hi : (interior (erode K.pts s H)).Nonempty) :
    ∃ t > s, (interior (erode K.pts t H)).Nonempty := by
  obtain ⟨c,hc⟩ := hi
  obtain ⟨r,hr,hin⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R,hR,hout⟩ := hH.compact.isBounded.subset_ball_lt 0 0
  let d := (r/2)/R
  have hd : 0 < d := by unfold d; positivity
  have he : d*R = r/2 := div_mul_cancel₀ _ hR.ne'
  refine ⟨s+d,lt_add_of_pos_right _ hd,c,interior_maximal ?_ isOpen_ball
    (mem_ball_self (half_pos hr))⟩
  intro x hx y hy
  have hxy : x + d • y ∈ closedBall c r := by
    have h := hout hy
    rw [mem_ball,dist_zero_right] at h
    rw [mem_ball,dist_eq_norm] at hx
    rw [mem_closedBall,dist_eq_norm,add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hd.le]
    linarith only [hx,he,mul_lt_mul_of_pos_left h hd]
  rw [add_smul,← add_assoc,add_right_comm]
  exact hin hxy y hy

def positiveTimes (K : Body) (H : Set Plane) :=
  {t : ℝ | 0 ≤ t ∧ (interior (erode K.pts t H)).Nonempty}

lemma last_time (K : Body) (hH : Figure H) (h0 : 0 ∈ H) (hp : 0 < volume.real H) :
    ∃ ρ > 0, (∀ t ∈ Ioo 0 ρ, (interior (erode K.pts t H)).Nonempty) ∧
      volume.real (erode K.pts ρ H) = 0 := by
  let S := positiveTimes K H
  have hb : BddAbove S := by
    refine ⟨Real.sqrt (area K / volume.real H),fun t ht => ?_⟩
    have h := erosion_area_le (K:=K) (H:=H) ht.1 (ht.2.mono interior_subset)
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hp).mpr h)
  have hz : erode K.pts 0 H = K.pts := by
    apply Subset.antisymm (erode_subset _ h0 _)
    exact fun x hx y _ => by simpa using hx
  obtain ⟨u,hu,hi⟩ := longer_erosion (K:=K) (s:=0) hH (by rw [hz];exact K.inside)
  have hm : u ∈ S := ⟨hu.le,hi⟩
  have hpos := hu.trans_le (le_csSup hb hm)
  refine ⟨sSup S,hpos,?_,empty_interior_area (Erosion.convex _ _ _) ?_⟩
  · intro t ht
    obtain ⟨v,hv,h⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨u,hm⟩) ht.2
    exact hv.2.mono (interior_mono (erode_nested hH h0 ht.1.le h.le))
  intro hi
  obtain ⟨v,hv,h⟩ := longer_erosion hH hi
  exact hv.not_ge (le_csSup hb (show v ∈ S from ⟨(hpos.trans hv).le,h⟩))

end Polygon.CornerRate
