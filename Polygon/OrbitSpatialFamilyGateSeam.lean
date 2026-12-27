import Polygon.OrbitSpatialForcingMobile

/-! # Exact alignment of consecutive physical passage charts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Angular Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {x ξ p v : Plane}
    {r : ℝ} {i j : Option (Fin n)} {c : List (Fin n)}

lemma diskChart.unique_at (H : Arena z K) (hi : diskChart z K x r i)
    (hj : diskChart z K x r j) : i = j := by
  cases i with
  | some i =>
    obtain ⟨p,hp,hx,_⟩ := hi
    exact (hj.label H hp hx).symm
  | none =>
    cases j with
    | none => rfl
    | some j =>
      obtain ⟨p,hp,hx,_⟩ := hj
      exact hi.label H hp hx

lemma view_empty (K : Body) (z : space n) (i : Option (Fin n)) (f : Ambient) :
    view K z [] i f = fold (room K) z i f := by
  have he : Region.pull (Path.iso z []) f = f := by
    apply Lp.ext
    filter_upwards [Region.pull_ae (Path.iso z []) f] with p hp
    exact hp
  rw [view,he,List.length_nil,pow_zero,one_smul]

/-- A retained endpoint already in the polygon can be launched on either
sheet. Its signed incoming view is exactly the outgoing fold. -/
theorem view_from_fold (H : Arena z K) (hx : x ∈ K.pts)
    (J : Lift z K x ξ c p v) (hr : 0 < r)
    (hi : diskChart z K x r i) (hj : diskChart z K p r j) (f : Ambient) :
    p = x ∧ j = i ∧ view K z c j f = fold (room K) z i f := by
  have he : Path.iso z c p = x := by
    simpa only [line,zero_smul,add_zero] using J.line_eq 0
  have hl := J.length
  cases c with
  | nil =>
    change p = x at he
    subst p
    have h := hj.unique_at H hi
    exact ⟨rfl,h,by rw [h,view_empty]⟩
  | cons a l =>
    have hnil : l = [] := by simpa using hl
    subst l
    change reflectSide a z p = x at he
    have hmid : (2:ℝ)⁻¹ • point a z + (2:ℝ)⁻¹ • point (a+1) z ∈ edge z a :=
      ⟨(2:ℝ)⁻¹,(2:ℝ)⁻¹,by norm_num,by norm_num,by norm_num,rfl⟩
    have hface : face z a p = 1 := by
      have hh := (H.inside _).mp hx a
      rw [← he,H.mirror_face hmid] at hh
      linarith [(H.inside _).mp J.start.1 a]
    have hf : p ∈ frontier K.pts :=
      ⟨subset_closure J.start.1,fun h => hface.not_lt ((H.strict _).mp h a)⟩
    have hpa : p ∈ edge z a := by
      cases j with
      | none => exact (hf.2 (hj (mem_ball_self hr))).elim
      | some k =>
        obtain ⟨_,_,_,hk⟩ := hj
        have hp := ((hk p (mem_ball_self hr)).2.2.2 hf).1
        have hka : k = a := Classical.byContradiction fun h => (H.hit_strict h hp).ne hface
        rwa [← hka]
    rw [reflect_fixed hpa] at he
    subst p
    have h := hj.unique_at H hi
    refine ⟨rfl,h,?_⟩
    exact (view_flip H hj hpa (mem_ball_self hr) [] f).trans (by rw [h,view_empty])

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
