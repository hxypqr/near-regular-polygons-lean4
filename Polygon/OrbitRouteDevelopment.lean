import Polygon.OrbitRouteMirrors
import Polygon.OrbitRouteImages

/-! # The direct sheets of the moving sector are physical edge developments

The polar frame and the image index are exactly those of the local
Sommerfeld formula. The image word acts on the source. Its reverse,
acting on the terminal point, is the usual unfolding of a flight. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors

open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet.Spectral Cone Cone.Slab
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
  {x y : Plane} {α R : ℝ} {e : Bool} {j : ℤ}

lemma local_left (G : Tail.Fan.NormalData K z) (i : Fin n)
    (hx : centerFrame z i x = Sector.point α R) :
    centerFrame z i (reflectSide i z x) = Sector.point (-α) R := by
  have he : Tangential.face (theta z i) (point (i+1) z) =
      Tangential.face (theta z i) (point i z) := (G.ends i).2.trans (G.ends i).1.symm
  simpa only [centerFrame,mul_zero,zero_sub] using polar_mirror G (a:=theta z i)
    (δ:=0) i he (Or.inl (add_zero _)) hx

lemma local_right (G : Tail.Fan.NormalData K z) (i : Fin n)
    (hx : centerFrame z i x = Sector.point α R) :
    centerFrame z i (reflectSide (i+1) z x) =
      Sector.point (2*(π-Tail.Fan.delta z i)-α) R := by
  have hh := polar_mirror G (a:=theta z i) (δ:=Tail.Fan.delta z i)
    (q:=point (i+1) z) (i+1) rfl (G.adjacent i) hx
  rw [show 2*(π-Tail.Fan.delta z i)-α = (-2*Tail.Fan.delta z i-α) + 2*π by ring,
    show ∀ a, Sector.point (a+2*π) R = Sector.point a R by
      intro a;rw [Sector.point,Sector.point,sin_add_two_pi,cos_add_two_pi]]
  exact hh

theorem image_of_data (G : Tail.Fan.NormalData K z) (i : Fin n)
    (hd : Tail.Fan.delta z i < π/2)
    (hx : Sector.azimuth (centerFrame z i x) ∈ Icc 0 (π-Tail.Fan.delta z i))
    (hy : Sector.azimuth (centerFrame z i y) ∈ Icc 0 (π-Tail.Fan.delta z i))
    (hp : centerFrame z i x = Sector.point (Sector.azimuth (centerFrame z i x)) (‖centerFrame z i x‖^2))
    (h : |angleAt (physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e) j| ≤ π) :
    virtualSource (Tail.Fan.delta z i) (centerFrame z i x) e j =
      centerFrame z i (Shear.Path.iso z (imageWord i e j) x) := by
  have hl := local_left G i hp
  have hr := local_right G i hp
  rcases obtuse_closed ⟨(G.gap i).1,hd⟩ hx hy h with
    ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · simpa [imageWord,virtualSource,Shear.Path.iso_move,Shear.move] using hp.symm
  · simp only [imageWord,Bool.false_eq_true,if_false,one_ne_zero,if_true]
    change _ = centerFrame z i (reflectSide (i+1) z (reflectSide i z x))
    rw [local_right G i hl]
    simp [virtualSource]
    ring_nf
  · norm_num [imageWord]
    change _ = centerFrame z i (reflectSide i z (reflectSide (i+1) z x))
    rw [local_left G i hr]
    norm_num [virtualSource]
    ring_nf
  · simp only [imageWord,if_true]
    change _ = centerFrame z i (reflectSide i z x)
    rw [hl]
    simp [virtualSource]
  · norm_num [imageWord]
    change _ = centerFrame z i (reflectSide (i+1) z x)
    rw [hr]
    norm_num [virtualSource]
    ring_nf

theorem physical_image (G : Tail.Fan.NormalData K z) (i : Fin n)
    (hd : Tail.Fan.delta z i < π/2)
    (hx : x ∈ interior (sector (displaced z) i).pts)
    (hy : y ∈ interior (sector (displaced z) i).pts)
    (h : |angleAt (physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e) j| ≤ π) :
    virtualSource (Tail.Fan.delta z i) (centerFrame z i x) e j =
      centerFrame z i (Shear.Path.iso z (imageWord i e j) x) := by
  have hx' := (in_sector G i x).mp hx
  have hy' := (in_sector G i y).mp hy
  have hp := (Sector.azimuth_data (G.gap i) hx').2.2.symm
  exact image_of_data G i hd (Ioo_subset_Icc_self (Sector.azimuth_data (G.gap i) hx').2.1)
    (Ioo_subset_Icc_self (Sector.azimuth_data (G.gap i) hy').2.1) hp h

theorem physical_distance (G : Tail.Fan.NormalData K z) (i : Fin n)
    (hd : Tail.Fan.delta z i < π/2)
    (hx : x ∈ interior (sector (displaced z) i).pts)
    (hy : y ∈ interior (sector (displaced z) i).pts)
    (h : |angleAt (physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e) j| ≤ π) :
    distanceAt (physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e) j =
      dist (Shear.Path.iso z (imageWord i e j).reverse y) x := by
  rw [image_circle (G.gap i) ((in_sector G i _).mp hy),physical_image G i hd hx hy h,
    centerFrame,Region.frame_dist,Shear.Path.iso_reverse]
  rw [← (Shear.Path.iso z (imageWord i e j)).dist_eq
    ((Shear.Path.iso z (imageWord i e j))⁻¹ y) x]
  simp

end Polygon.Transfer.NormalForm.Sectors
