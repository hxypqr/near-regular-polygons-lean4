import Polygon.OrbitRouteGap

/-! # From physical flights to the finite alphabet

The normalization starts with a physical trip, with arbitrary positive
duration and nonzero incoming velocity. There is no requirement that
the development at the reference polygon be nontrivial. At bounded
travel time this follows uniformly from separation and continuity. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set Filter Topology OrbitMark Transfer.Ray

variable {n : ℕ} [NeZero n] {x : space n} {K : Body} {i j : Fin n}
    {p q v : Plane} {t s : ℝ} {w : List (Fin n)}

lemma Trip.open_out (h : Trip x K q p v t w) : move x w q = line p v t := by
  induction h with
  | stop _ he _ => exact he.symm
  | step _ he _ ih =>
    rw [move,Function.comp_apply,ih,← reflect_shift _ he]
    exact bounce_twice _ _ _

omit [NeZero n] in
private lemma rescaled_line (p v : Plane) (t : ℝ) (hs : 0 < s) :
    line p (s • v) (t/s) = line p v t := by
  rw [line,line,smul_smul,div_mul_cancel₀ _ hs.ne']

omit [NeZero n] in
private lemma rescaled_flight (h : Flight K p v t) (hs : 0 < s) :
    Flight K p (s • v) (t/s) := by
  refine ⟨div_pos h.pos hs,?_,by rw [rescaled_line _ _ _ hs];exact h.ends⟩
  intro r hr
  rw [line,smul_smul]
  exact h.inside _ ⟨mul_pos hr.1 hs,(lt_div_iff₀ hs).mp hr.2⟩

lemma Trip.dilate (h : Trip x K q p v t w) (hs : 0 < s) :
    Trip x K q p (s • v) (t/s) w := by
  induction h with
  | stop hf he hq =>
    exact .stop (rescaled_flight hf hs) ((rescaled_line _ _ _ hs).trans he) hq
  | @step p v t a i l hf he _ ih =>
    apply Trip.step (rescaled_flight hf hs)
    · rw [rescaled_line _ _ _ hs]
      exact he
    · have hsm : reflect x i (s • v) = s • reflect x i v := by
        rw [reflect,reflect,real_inner_smul_right,smul_sub,smul_smul]
        congr 2
        ring
      rw [rescaled_line _ _ _ hs,hsm,← sub_div]
      exact ih

lemma Trip.trip_length (h : Trip x K (point j x) (point i x) v t w) :
    dist (unfolded j w x) (point i x) = t * ‖v‖ := by
  rw [moved_endpoint,h.open_out,dist_comm]
  exact flight_norm h.pos

lemma NearTable.travel_minimum (H : NearTable x K)
    (h : Trip x K (point j x) (point i x) v t w) (hv : v ≠ 0) :
    3/4 ≤ t * ‖v‖ := by
  cases w with
  | nil =>
    have hd := h.trip_length
    rw [unfolded] at hd
    have hne : j ≠ i := by
      intro he
      rw [he,dist_self] at hd
      exact (mul_pos h.pos (norm_pos_iff.mpr hv)).ne hd
    exact (H.corners hne).trans hd.le
  | cons k l =>
    cases h with
    | @step _ _ _ a _ _ hf he hu =>
      have hh : face x k (point i x) ≠ 1 := by
        intro ha
        have hb := H.hit_eq he
        have hc := (H.strict _).mp (hf.inside _ ⟨half_pos hf.pos,half_lt_self hf.pos⟩) k
        rw [line,map_add,map_smul,smul_eq_mul,ha] at hb hc
        linarith
      have h₁ : i ≠ k := by intro hi;apply hh;rw [hi];exact (H.ends k).1
      have h₂ : i ≠ k+1 := by intro hi;apply hh;rw [hi];exact (H.ends k).2
      have hgap := H.vertex_gap he h₁ h₂
      rw [flight_norm hf.pos] at hgap
      exact hgap.trans (mul_le_mul_of_nonneg_right (by linarith [hu.pos]) (norm_nonneg _))

theorem normalize_trips (hn : 5 ≤ n) (hK : Regular n K) (B : ℝ) :
    ∀ᶠ x in 𝓝 (0 : space n), ∀ {i j : Fin n} {v : Plane} {t : ℝ} {w : List (Fin n)},
      Trip x (OrbitFactor.body (by omega) hK x) (point j x) (point i x) v t w →
      v ≠ 0 → t*‖v‖ ≤ B →
      ∃ M ∈ letters n B, M.start = i ∧ M.finish = j ∧ M.word = w ∧
        velocity M x = t • v ∧ M.length x = t*‖v‖ ∧
        Trajectory (OrbitFactor.body (by omega) hK x) M x := by
  haveI := (finite_alphabet n B).fintype
  have hh (i j : Fin n) (w : alphabet n B) :
      ∀ᶠ x in 𝓝 (0 : space n), unfolded j w.1 0 = point i 0 →
        dist (unfolded j w.1 x) (point i x) < 3/4 := by
    by_cases he : unfolded j w.1 0 = point i 0
    · have h := (unfolded_smooth (by omega) j w.1).continuousAt.dist (point_smooth i).continuousAt
      exact (h.eventually (gt_mem_nhds (by rw [he,dist_self];norm_num))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  filter_upwards [near_tables hn hK,eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr (hh i j)] with x H hx i j v t w h hv hb
  have hw := H.word h.run hb
  have hne : unfolded j w 0 ≠ point i 0 := by
    intro he
    have hh' := hx i j ⟨w,hw⟩ he
    change dist (unfolded j w x) (point i x) < 3/4 at hh'
    rw [h.trip_length] at hh'
    exact hh'.not_ge (H.travel_minimum h hv)
  let M : Leg n := ⟨i,j,w,hne⟩
  have hvel : velocity M x = t • v := by
    change unfolded j w x - point i x = _
    rw [moved_endpoint,h.open_out,line,add_sub_cancel_left]
  refine ⟨M,hw,rfl,rfl,rfl,hvel,?_,?_⟩
  · exact (dist_eq_norm ..).symm.trans h.trip_length
  · rw [Trajectory,hvel]
    have h' := h.dilate h.pos
    rw [div_self h.pos.ne'] at h'
    exact h'

end Polygon.Transfer.Shear.Billiard
