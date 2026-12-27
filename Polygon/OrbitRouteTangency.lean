import Polygon.OrbitRouteTimedTest

/-! # Transport of a two-sided variation near a closed-side sample

At an open edge the variation is projected into the moving tangent
line. In a fixed neighborhood its short translations preserve the
polygon in both directions. No boundary integration term is needed. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set Filter Topology OrbitMark OrbitFactor Tail.Fan
variable {n : ℕ} [NeZero n] {K : Body} {p d : Plane}

lemma face_continuous (hn : 3 ≤ n) (i : Fin n) (p : Plane) :
    ContinuousAt (fun v : space n × Plane => face v.1 i v.2) (0,p) := by
  have he (j : Fin n) : ContinuousAt (fun v : space n × Plane => displaced v.1 j) (0,p) :=
    (point_smooth j).continuousAt.comp (f:=Prod.fst) (x:=(0,p)) continuousAt_fst
  have hc {f g : space n × Plane → Plane} (hf : ContinuousAt f (0,p)) (hg : ContinuousAt g (0,p)) :
      ContinuousAt (fun v => Polygon.Selection.wedge (f v) (g v)) (0,p) := by
    unfold Polygon.Selection.wedge
    fun_prop
  exact ((hc (he i) continuousAt_snd).add (hc continuousAt_snd (he (i+1)))).div
    (hc (he i) (he (i+1))) ((oriented_hulls hn).self_of_nhds.orientation i).ne'

lemma two_sided (H : Arena (0:space n) K) {i : Fin n} (he : face 0 i p = 1)
    (hd : ∀ᶠ t : ℝ in 𝓝 0, p + t • d ∈ K.pts) : face 0 i d = 0 := by
  have ha : ∀ᶠ t : ℝ in 𝓝 0, t * face 0 i d ≤ 0 := by
    filter_upwards [hd] with t ht
    have hh := (H.inside _).mp ht i
    simpa only [map_add,map_smul,he,smul_eq_mul,add_le_iff_nonpos_right] using hh
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp ha
  have h₁ : (r/2) * face 0 i d ≤ 0 := hu (a:=r/2) (by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr] using half_lt_self hr)
  have h₂ : -(r/2) * face 0 i d ≤ 0 := hu (a:=-(r/2)) (by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr] using half_lt_self hr)
  exact (mul_eq_zero.mp (show r/2 * face 0 i d = 0 by linarith)).resolve_left (half_pos hr).ne'

lemma transport_direction (hn : 3 ≤ n) (hK : Regular n K)
    (hp : p ∈ (body hn hK 0).pts) (hne : ∀ i, p ≠ point i (0:space n))
    (hd : ∀ᶠ t : ℝ in 𝓝 0, p + t • d ∈ (body hn hK 0).pts) :
    ∃ D : space n → Plane, D 0 = d ∧ ContinuousAt D 0 ∧
      ∀ i, face 0 i p = 1 → ∀ᶠ z in 𝓝 (0:space n), face z i (D z) = 0 := by
  by_cases hh : ∃ i : Fin n, face 0 i p = 1
  · obtain ⟨i,hi⟩ := hh
    have H := (Billiard.nearby hn hK).self_of_nhds
    have ht := two_sided H hi hd
    have he := ((H.active hp hi).resolve_left (hne i)).resolve_left (hne (i+1))
    let D := fun z => d - face z i d • point i z
    refine ⟨D,by simp [D,ht],?_,?_⟩
    · have hc : ContinuousAt (fun z => face z i d) 0 :=
        (face_continuous hn i d).comp (f:=fun z : space n => (z,d)) (x:=0) (by fun_prop)
      exact continuousAt_const.sub (hc.smul (point_smooth i).continuousAt)
    intro j hj
    have hu : i = j := by_contra fun hij => (H.hit_strict hij he).ne hj
    subst j
    filter_upwards [Billiard.nearby hn hK] with z hz
    simp only [D,map_sub,map_smul,(hz.ends i).1,smul_eq_mul,mul_one,sub_self]
  refine ⟨fun _ => d,rfl,continuousAt_const,?_⟩
  exact fun i hi => (hh ⟨i,hi⟩).elim

theorem local_translation (hn : 3 ≤ n) (hK : Regular n K)
    (hp : p ∈ (body hn hK 0).pts) (hne : ∀ i, p ≠ point i (0:space n))
    (hd : ∀ᶠ t : ℝ in 𝓝 0, p + t • d ∈ (body hn hK 0).pts) :
    ∃ D : space n → Plane, D 0 = d ∧ ContinuousAt D 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ z in 𝓝 (0:space n), ∀ y, dist y p < ρ →
        ∀ u : ℝ, |u| < ρ → (y + u • D z ∈ (body hn hK z).pts ↔ y ∈ (body hn hK z).pts) := by
  obtain ⟨D,he,hc,ht⟩ := transport_direction hn hK hp hne hd
  let X := space n × Plane × ℝ
  let o : X := (0,p,0)
  have hz : ContinuousAt (fun v : X => v.1) o := continuousAt_fst
  have hy : ContinuousAt (fun v : X => v.2.1) o := by unfold X; fun_prop
  have hu : ContinuousAt (fun v : X => v.2.2) o := by unfold X; fun_prop
  have hf (i : Fin n) : ∀ᶠ v : X in 𝓝 o,
      face v.1 i (v.2.1 + v.2.2 • D v.1) ≤ 1 ↔ face v.1 i v.2.1 ≤ 1 := by
    rcases ((Billiard.nearby hn hK).self_of_nhds.inside _ |>.mp hp i).eq_or_lt with h|h
    · filter_upwards [hz.eventually (ht i h)] with v hv
      simp [map_add,map_smul,hv]
    have hm : ∀ᶠ v : X in 𝓝 o, face v.1 i v.2.1 < 1 :=
      ((face_continuous hn i p).tendsto.comp (hz.prodMk_nhds hy)).eventually (gt_mem_nhds h)
    have hq : ContinuousAt (fun v : X => v.2.1 + v.2.2 • D v.1) o :=
      hy.add (hu.smul (hc.comp (f:=Prod.fst) (x:=o) hz))
    have hq' : Tendsto (fun v : X => v.2.1 + v.2.2 • D v.1) (𝓝 o) (𝓝 p) := by
      simpa only [o,zero_smul,add_zero] using hq.tendsto
    have hv : ∀ᶠ v : X in 𝓝 o, face v.1 i (v.2.1 + v.2.2 • D v.1) < 1 :=
      ((face_continuous hn i p).tendsto.comp (hz.tendsto.prodMk_nhds hq')).eventually (gt_mem_nhds h)
    filter_upwards [hm,hv] with v h₁ h₂ using iff_of_true h₂.le h₁.le
  obtain ⟨ρ,hρ,hf'⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hf)
  refine ⟨D,he,hc,ρ,hρ,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:space n) hρ,Billiard.nearby hn hK] with z h₁ H y h₂ u h₃
  rw [H.inside,H.inside]
  exact forall_congr' <| hf' (a:=(z,y,u)) (by
    change dist (z,y,u) ((0:space n),p,(0:ℝ)) < ρ
    simpa only [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] using
      And.intro (Metric.mem_ball.mp h₁) (And.intro h₂ h₃))

end Polygon.Transfer.Shear.Billiard
