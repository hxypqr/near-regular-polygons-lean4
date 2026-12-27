import Polygon.BridgeDistance
import Polygon.Arclength

/-! The adjacent half planes suffice throughout the open unit
neighborhood about an interior point of the reference edge. -/
noncomputable section
namespace Polygon.Chord
open Set Real Tangential Contact Metric Topology Filter

variable {n : ℕ} [NeZero n] {R : Body}

def below (i : Fin n) := {x : Plane | dot (normal n i) x < apothem n}

omit [NeZero n] in
lemma below_open (i : Fin n) : IsOpen (below i) :=
  isOpen_lt (dot _).continuous_of_finiteDimensional continuous_const

omit [NeZero n] in
lemma below_convex (i : Fin n) : Convex ℝ (below i) :=
  convex_halfSpace_lt (dot _).isLinear _

lemma reg (hn : 3 ≤ n) (hR : Regular n R) :
    R.pts = region (normal n) (fun _ => apothem n) :=
  hR.2.trans ((reference_frame hn).hull hn).symm

lemma inside (hn : 3 ≤ n) (hR : Regular n R) (x : Plane) :
    x ∈ interior R.pts ↔ ∀ i : Fin n, x ∈ below i := by
  constructor
  · intro hx i
    have hs : Function.Surjective (dot (normal n i)) := by
      intro r
      refine ⟨r • normal n i,?_⟩
      rw [map_smul,dot_eval,real_inner_self_eq_norm_sq,normal,ray_norm zero_le_one,
        one_pow,smul_eq_mul,mul_one]
    have hm : MapsTo (dot (normal n i)) R.pts (Iic (apothem n)) := by
      rw [reg hn hR]
      exact fun _ hy => hy i
    have hh := ((dot _).isOpenMap_of_finiteDimensional hs).mapsTo_interior hm hx
    rw [interior_Iic] at hh
    exact hh
  · intro h
    refine mem_interior_iff_mem_nhds.mpr ?_
    rw [reg hn hR]
    change ∀ᶠ y in 𝓝 x, ∀ i : Fin n, dot (normal n i) y ≤ apothem n
    rw [eventually_all]
    intro i
    exact ((below_open i).eventually_mem (h i)).mono fun _ hy =>
      (show dot (normal n i) _ < apothem n from hy).le

lemma base_below (hn : 3 ≤ n) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (i : Fin n) (hi : i ≠ 0) : onEdge (0:Fin n) s ∈ below i := by
  have h := reference_frame hn
  have hx : dot (normal n i) (vertex n 0) ≤ apothem n := h.vertex_mem 0 i
  have hy : dot (normal n i) (vertex n 1) ≤ apothem n := h.vertex_mem 1 i
  change dot _ _ < _
  rw [onEdge,along,zero_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases he : (0:Fin n) = i+1
  · have hi' : (1:Fin n) ≠ i := by
      intro e
      have hm : (1:Fin n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
      have := advance hn i
      rw [← e] at he this
      have hv := congrArg Fin.val he
      rw [Fin.val_zero] at hv
      omega
    have ht : dot (normal n i) (vertex n 1) < apothem n := h.strict i 1 hi' (by rw [← he]; simpa using (Frame.adjacent_ne hn 0).2.1)
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs'.le)]
  · have ht := h.strict i 0 (Ne.symm hi) he
    nlinarith [mul_lt_mul_of_pos_left ht (sub_pos.mpr hs'),mul_le_mul_of_nonneg_left hy hs.le]


lemma contained (hn : 3 ≤ n) (hR : Regular n R)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {x : Plane}
    (h₀ : x ∈ below (0:Fin n)) (hl : x ∈ below ((0:Fin n)-1))
    (hr : x ∈ below (1:Fin n))
    (hd : dist (onEdge (0:Fin n) s) x ^ 2 < 1) : x ∈ interior R.pts := by
  let p := onEdge (0:Fin n) s
  let U := ⋂ i : {i : Fin n // i ≠ 0}, below i.val
  let T := segment ℝ p x
  have hp : p ∈ U := mem_iInter.mpr fun i => base_below hn hs hs' _ i.property
  have hb : T ⊆ ball p 1 :=
    (convex_ball p 1).segment_subset (mem_ball_self zero_lt_one)
      (mem_ball.mpr (by rw [dist_comm]; change dist p x ^ 2 < 1 at hd; nlinarith))
  have hh (i : Fin n) (hi : i ≠ 0) (hx : x ∈ below i) : T ⊆ below i :=
    (below_convex i).segment_subset (mem_iInter.mp hp ⟨i,hi⟩) hx
  have hr' : (1:Fin n) ≠ 0 := by simpa using (Frame.adjacent_ne hn 0).2.1
  have hsub : T ⊆ U ∪ R.ptsᶜ := by
    intro y hy
    by_cases h : y ∈ R.pts
    · left
      rw [reg hn hR] at h
      apply mem_iInter.mpr
      rintro ⟨i,hi⟩
      change dot (normal n i) y < apothem n
      apply lt_of_le_of_ne (h i)
      intro he
      have h₁ : i ≠ 1 := by
        rintro rfl
        exact (show dot (normal n 1) y < apothem n from hh 1 hr' hr hy).ne he
      have h₂ : i ≠ 0-1 := by
        rintro rfl
        exact (show dot (normal n (0-1)) y < apothem n from
          hh _ (Frame.adjacent_ne hn 0).1 hl hy).ne he
      have hi' : i.val ≠ 0 := fun e => hi (Fin.ext e)
      have hj : i.val ≠ 1 := by
        intro e
        apply h₁
        exact Fin.ext (by rw [e,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)])
      have hk : i.val + 2 ≤ n := by
        by_contra! hk
        apply h₂
        apply eq_sub_iff_add_eq.mpr
        apply Fin.ext
        rw [Fin.val_zero]
        rcases advance hn i with ht | ht
        · have hk' := (i+1).isLt
          rw [ht] at hk'
          omega
        · exact ht.1
      obtain ⟨hv,_,hy'⟩ := (reference_frame hn).along hn h i he
      have hv' := distance hn (k := i) (by omega) hk ⟨hs.le,hs'.le⟩ hv
      have he' : y = onEdge i (Frame.fraction (normal n) (vertex n) (fun _ => apothem n) i y) := by
        refine hy'.trans ?_
        unfold onEdge along
        module
      have hh' : 1 ≤ dist p y ^ 2 := by
        rw [he']
        exact (le_add_of_nonneg_right (sq_nonneg _)).trans hv'
      have hlt := mem_ball.mp (hb hy)
      rw [dist_comm] at hlt
      nlinarith [dist_nonneg (x := p) (y := y)]
    · exact Or.inr h
  have hc : IsPreconnected T := (convex_segment p x).isPreconnected
  have hn' : x ∈ R.pts := by
    by_contra hx
    obtain ⟨y,hyt,hu,hy⟩ := hc U R.ptsᶜ (isOpen_iInter_of_finite fun i => below_open i.val)
      R.compact.isClosed.isOpen_compl hsub ⟨p,left_mem_segment ℝ p x,hp⟩ ⟨x,right_mem_segment ℝ p x,hx⟩
    apply hy
    rw [reg hn hR]
    intro i
    by_cases hi : i = 0
    · subst i
      have hbase : dot (normal n 0) p ≤ apothem n := by
        unfold p onEdge along
        rw [map_add,map_smul,map_smul,(reference_frame hn).start,(reference_frame hn).finish,
          smul_eq_mul,smul_eq_mul]
        linarith
      exact (convex_halfSpace_le (dot (normal n 0)).isLinear (apothem n)).segment_subset
        hbase (show dot (normal n 0) x < apothem n from h₀).le hyt
    · exact (show dot (normal n i) y < apothem n from mem_iInter.mp hu ⟨i,hi⟩).le
  rw [inside hn hR]
  intro i
  by_cases hi : i = 0
  · rwa [hi]
  · exact mem_iInter.mp ((hsub (right_mem_segment ℝ p x)).resolve_right
      (not_not.mpr hn')) ⟨i,hi⟩

end Polygon.Chord
