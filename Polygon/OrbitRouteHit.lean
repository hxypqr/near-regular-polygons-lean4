import Polygon.OrbitRoutePatch
import Polygon.OrbitRouteCoordinates

/-! # The visible straight segment hits the indicated open side

The sector is used only inside its comparison ball. A hit may occur
right at a sampling point. The less-than-pi condition excludes hits
at the apex. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Tail.Fan OrbitMark OrbitFactor CornerRate Tangential Shear
open Billiard
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n}
    {x y p c : Plane} {α β R : ℝ}

lemma lower_open (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (P : PatchFaces K z i (i+1) c R) (hp : dist p c < R)
    (h : OnRay z i p 0) : p ∈ edge z i := by
  obtain ⟨r,hr,he,_⟩ := h.lower
  obtain ⟨s,hs,hf,_⟩ := h.upper G
  have hd := G.gap i
  have ht := mul_pos hs (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hd.2)
    (sub_lt_self π hd.1))
  rw [map_sub,sin_zero,mul_zero,neg_zero] at he
  rw [map_sub,sub_zero] at hf
  apply P.edge H G hp
  · exact (sub_eq_zero.mp he).trans (G.ends i).2
  · exact (sub_neg.mp (hf.trans_lt (neg_neg_of_pos ht))).trans_eq (G.ends (i+1)).1

lemma upper_open (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (P : PatchFaces K z i (i+1) c R) (hp : dist p c < R)
    (h : OnRay z i p (π-Tail.Fan.delta z i)) : p ∈ edge z (i+1) := by
  obtain ⟨r,hr,he,_⟩ := h.upper G
  obtain ⟨s,hs,hf,_⟩ := h.lower
  have hd := G.gap i
  have ht := mul_pos hs (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hd.2)
    (sub_lt_self π hd.1))
  rw [map_sub,sub_self,sin_zero,mul_zero,neg_zero] at he
  rw [map_sub] at hf
  apply P.swap.edge H G hp
  · exact (sub_eq_zero.mp he).trans (G.ends (i+1)).1
  · exact (sub_neg.mp (hf.trans_lt (neg_neg_of_pos ht))).trans_eq (G.ends i).2

lemma lower_hit (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (P : PatchFaces K z i (i+1) c R)
    (hx : OnRay z i x α) (hy : OnRay z i y β)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hh : α+β < π)
    (ht : dist x c + dist x (reflectSide i z y) < R) :
    ∃ p ∈ edge z i, OnRay z i p 0 ∧
      dist x p + dist p y = dist x (reflectSide i z y) := by
  obtain ⟨r,hr,h₁,h₂⟩ := hx.lower
  obtain ⟨s,hs,h₃,h₄⟩ := (hy.left G).lower
  rw [sin_neg,mul_neg,neg_neg] at h₃
  rw [cos_neg] at h₄
  obtain ⟨p,hp,hf,hd⟩ := ray_cross _ _ _ _ _ hr hs ha hb hh h₁ h₂ h₃ h₄
  have he := (mem_segment_iff_wbtw.mp hp).dist_add_dist
  have hu : dist p c < R := by
    linarith [dist_triangle p x c,dist_comm x p,show 0 ≤ dist p (reflectSide i z y) from dist_nonneg]
  have hv := OnRay.base hf hd
  have hm := lower_open H G P hu hv
  have hs : dist p (reflectSide i z y) = dist p y := Contacts.side_dist hm y []
  rw [hs] at he
  exact ⟨p,hm,hv,he⟩

lemma upper_hit (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (P : PatchFaces K z i (i+1) c R)
    (hx : OnRay z i x α) (hy : OnRay z i y β)
    (ha : 0 ≤ π-Tail.Fan.delta z i-α) (hb : 0 ≤ π-Tail.Fan.delta z i-β)
    (hh : (π-Tail.Fan.delta z i-α)+(π-Tail.Fan.delta z i-β) < π)
    (ht : dist x c + dist x (reflectSide (i+1) z y) < R) :
    ∃ p ∈ edge z (i+1), OnRay z i p (π-Tail.Fan.delta z i) ∧
      dist x p + dist p y = dist x (reflectSide (i+1) z y) := by
  obtain ⟨r,hr,h₁,h₂⟩ := hx.upper G
  obtain ⟨s,hs,h₃,h₄⟩ := (hy.right G).upper G
  have hv : π-Tail.Fan.delta z i-(2*(π-Tail.Fan.delta z i)-β) =
      -(π-Tail.Fan.delta z i-β) := by ring
  rw [hv,sin_neg,mul_neg,neg_neg] at h₃
  rw [hv,cos_neg] at h₄
  obtain ⟨p,hp,hf,hd⟩ := ray_cross _ _ _ _ _ hr hs ha hb hh h₁ h₂ h₃ h₄
  have he := (mem_segment_iff_wbtw.mp hp).dist_add_dist
  have hu : dist p c < R := by
    linarith [dist_triangle p x c,dist_comm x p,show 0 ≤ dist p (reflectSide (i+1) z y) from dist_nonneg]
  have hv := OnRay.top G hf hd
  have hm := upper_open H G P hu hv
  have hs : dist p (reflectSide (i+1) z y) = dist p y := Contacts.side_dist hm y []
  rw [hs] at he
  exact ⟨p,hm,hv,he⟩

end Polygon.Transfer.NormalForm.Sectors
