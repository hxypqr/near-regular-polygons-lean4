import Polygon.OrbitRouteHit

/-! # Every visible Sommerfeld image has an ordered physical contact record

Neither sample needs to be interior to the body. In particular a
reflection at time zero or at the terminal time is allowed here. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Tail.Fan OrbitMark OrbitFactor CornerRate Shear Shear.Billiard
open Cone Cone.Slab
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n}
    {x y c : Plane} {α β R : ℝ} {e : Bool} {j : ℤ}

lemma lower_pair (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (P : PatchFaces K z i (i+1) c R)
    (hx : OnRay z i x α) (hy : OnRay z i y β)
    (ha : α ∈ Icc 0 (π-Tail.Fan.delta z i)) (hb : β ∈ Icc 0 (π-Tail.Fan.delta z i))
    (hh : α-β + 2*(π-Tail.Fan.delta z i) < π)
    (ht : dist x c + dist x (reflectSide i z (reflectSide (i+1) z y)) < R) :
    Contacts z x y [i,i+1] (dist x (reflectSide i z (reflectSide (i+1) z y))) := by
  obtain ⟨p,hp,hr,he⟩ := lower_hit H G P hx (hy.right G) ha.1
    (by linarith [hb.1,hb.2]) (by linarith) ht
  obtain ⟨q,hq,_,he'⟩ := upper_hit H G P hr hy
    (by linarith [ha.1,ha.2]) (by linarith [hb.2]) (by linarith [ha.1])
    (by linarith [dist_triangle p x c,dist_comm p x])
  rw [←he,←he']
  exact .hit hp le_rfl (.hit hq le_rfl (.straight le_rfl))

lemma upper_pair (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (P : PatchFaces K z i (i+1) c R)
    (hx : OnRay z i x α) (hy : OnRay z i y β)
    (ha : α ∈ Icc 0 (π-Tail.Fan.delta z i)) (hb : β ∈ Icc 0 (π-Tail.Fan.delta z i))
    (hh : -π < α-β - 2*(π-Tail.Fan.delta z i))
    (ht : dist x c + dist x (reflectSide (i+1) z (reflectSide i z y)) < R) :
    Contacts z x y [i+1,i] (dist x (reflectSide (i+1) z (reflectSide i z y))) := by
  obtain ⟨p,hp,hr,he⟩ := upper_hit H G P hx (hy.left G)
    (by linarith [ha.2]) (by linarith [hb.1,hb.2]) (by linarith) ht
  obtain ⟨q,hq,_,he'⟩ := lower_hit H G P hr hy
    (by linarith [ha.1,ha.2]) hb.1 (by linarith [ha.2])
    (by linarith [dist_triangle p x c,dist_comm p x])
  rw [←he,←he']
  exact .hit hp le_rfl (.hit hq le_rfl (.straight le_rfl))

theorem visible_contacts (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (P : PatchFaces K z i (i+1) c R) (hd : Tail.Fan.delta z i < π/2)
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (hx' : centerFrame z i x ≠ 0) (hy' : centerFrame z i y ≠ 0)
    (hv : visible (physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e) j)
    (ht : dist x c + dist x (Path.iso z (imageWord i e j).reverse y) < R) :
    Contacts z x y (imageWord i e j).reverse (dist x (Path.iso z (imageWord i e j).reverse y)) := by
  have h₁ := (closed_reading G i hx hx').1
  have h₂ := (closed_reading G i hy hy').1
  have hu := OnRay.physical G hx hx'
  have hw := OnRay.physical G hy hy'
  rcases obtuse_closed ⟨(G.gap i).1,hd⟩ h₁ h₂ hv.le with
    ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · simp only [imageWord,Bool.false_eq_true,if_false,if_true,List.reverse_nil]
    exact .straight le_rfl
  · norm_num [imageWord] at ht ⊢
    norm_num [visible,angleAt,physicalRays,signedAngle,abs_lt] at hv
    exact lower_pair H G P hu hw h₁ h₂ (by linarith) ht
  · norm_num [imageWord] at ht ⊢
    norm_num [visible,angleAt,physicalRays,signedAngle,abs_lt] at hv
    exact upper_pair H G P hu hw h₁ h₂ (by linarith) ht
  · norm_num [imageWord] at ht ⊢
    norm_num [visible,angleAt,physicalRays,signedAngle,abs_lt] at hv
    obtain ⟨p,hp,_,he⟩ := lower_hit H G P hu hw h₁.1 h₂.1 (by linarith) ht
    change Contacts z x y [i] (dist x (reflectSide i z y))
    rw [←he]
    exact .hit hp le_rfl (.straight le_rfl)
  · norm_num [imageWord] at ht ⊢
    norm_num [visible,angleAt,physicalRays,signedAngle,abs_lt] at hv
    obtain ⟨p,hp,_,he⟩ := upper_hit H G P hu hw (by linarith [h₁.2])
      (by linarith [h₂.2]) (by linarith) ht
    change Contacts z x y [i+1] (dist x (reflectSide (i+1) z y))
    rw [←he]
    exact .hit hp le_rfl (.straight le_rfl)

end Polygon.Transfer.NormalForm.Sectors
