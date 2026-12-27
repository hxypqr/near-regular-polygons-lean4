import Polygon.OrbitRouteContacts
import Polygon.OrbitCylinderStairs

/-! # Equality of the contact cost forces the physical impact test

Consecutive duplicate edges have already been cancelled. The equality
case in the triangle inequality puts the contact strictly between the
current point and the developed terminal vertex. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Contacts
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i : Fin n}
    {p a q v : Plane} {w : List (Fin n)} {s t T : ℝ}

lemma tight (ha : a ∈ edge z i) (hs : dist p a ≤ s) (hc : Contacts z a q w t)
    (he : dist p (Path.iso z (i::w) q) = s+t) :
    dist a (Path.iso z w q) = t ∧ dist p a = s ∧ a ∈ segment ℝ p (Path.iso z (i::w) q) := by
  have hh := dist_triangle p a (Path.iso z (i::w) q)
  rw [side_dist ha,he] at hh
  have hu := hc.developed_bound
  refine ⟨by linarith,by linarith,mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp ?_)⟩
  rw [side_dist ha,he]
  linarith

lemma contact_time (H : Arena z K) (hq : q ∈ K.pts.extremePoints ℝ)
    (hp : p ≠ a) (ha : a ∈ edge z i) (hs : dist p a ≤ s) (hc : Contacts z a q w t)
    (he : dist p (Path.iso z (i::w) q) = s+t)
    (hu : Path.iso z (i::w) q = line p v T) (ht : 0 < T) :
    ∃ r ∈ Ioo 0 T, line p v r = a := by
  obtain ⟨hd,_,hseg⟩ := tight ha hs hc he
  obtain ⟨α,β,hα,hβ,h₁,h₂⟩ := hseg
  have h₃ : 0 < β := hβ.lt_of_ne fun h => by
    rw [←h,add_zero] at h₁
    rw [←h,h₁,zero_smul,one_smul,add_zero] at h₂
    exact hp h₂
  have h₄ : β < 1 := by
    by_contra! h
    have he' : α = 0 := by linarith
    have he'' : β = 1 := by linarith
    rw [he',he'',zero_smul,one_smul,zero_add] at h₂
    have hv := side_dist ha q w
    rw [h₂,dist_self,hd] at hv
    have hne : a ≠ q := fun h => Set.disjoint_left.mp (H.no_vertex i) ha (h.symm ▸ hq)
    linarith [dist_pos.mpr hne,hc.direct_bound]
  refine ⟨β*T,⟨mul_pos h₃ ht,mul_lt_of_lt_one_left ht h₄⟩,?_⟩
  rw [hu,show α = 1-β by linarith] at h₂
  rw [←h₂]
  unfold line
  module

theorem pass (H : Arena z K) (hq : q ∈ K.pts.extremePoints ℝ)
    (hc : Contacts z p q w s) (hsep : Separate w)
    (hp : ∀ j l, w = j::l → face z j p < 1)
    (he : dist p (Path.iso z w q) = s)
    (hu : Path.iso z w q = line p v T) (ht : 0 < T) :
    Pass z p v w := by
  induction hc generalizing v T with
  | straight => trivial
  | @hit p a q i w s t ha hs hc ih =>
    have h₁ := hp i w rfl
    have hne : p ≠ a := fun h => h₁.ne (h.symm ▸ H.hit_eq ha)
    obtain ⟨r,hr,hh⟩ := contact_time H hq hne ha hs hc he hu ht
    have hhit : line p v r ∈ edge z i := hh.symm ▸ ha
    have hout : 0 < face z i v := by
      have hh' := H.hit_eq hhit
      rw [line,map_add,map_smul,smul_eq_mul] at hh'
      exact pos_of_mul_pos_right (by linarith : 0 < r * face z i v) hr.1.le
    refine ⟨(criterion H p v i).mp ⟨hout,r,hhit⟩,?_⟩
    have hv : Path.iso z w q = line a (reflect z i v) (T-r) := by
      rw [←hh,←reflect_shift z hhit,← hu]
      exact (bounce_twice _ _ _).symm
    have h' := ih hq hsep.tail (fun j l he' => by
      subst w
      exact H.hit_strict hsep.1 ha) (tight ha hs hc he).1 hv (sub_pos.mpr hr.2)
    have hh' := h'.shift (-r)
    rw [←hh,show -r = 0-r by ring,← reflect_shift z hhit] at hh'
    simpa only [line,zero_smul,add_zero] using hh'

end Polygon.Transfer.Shear.Billiard.Contacts
