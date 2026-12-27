import Polygon.OrbitHexWaveLattice
import Polygon.OrbitHexWaveNorm

/-! The two short and four long possibilities for a primitive ray with
initial vertex zero. The reflected alternatives are actual D₆ images. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real OrbitMark Physical Transfer

variable {x y : ℤ} {b : ℕ}

def MirrorPair (a b x y : ℤ) :=
  (x = a ∧ y = b) ∨ (x = a+b ∧ y = -b)

set_option maxHeartbeats 600000 in
lemma short_options (hb : 0 < b) (h : Wedge x y)
    (ho : Orbit (-1-36*b) 1 x y) :
    MirrorPair (-1-36*b) 1 x y := by
  obtain ⟨u,v,hu,ho⟩ := ho
  unfold Wedge at h
  unfold MirrorPair
  rcases unit_list hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num at ho ⊢ <;> omega

set_option maxHeartbeats 600000 in
lemma long_options (hb : 0 < b) (h : Wedge x y)
    (ho : Orbit (-1-72*b) (2+36*b) x y) :
    MirrorPair (-1-72*b) (2+36*b) x y ∨ MirrorPair (-2-36*b) (1-36*b) x y := by
  obtain ⟨u,v,hu,ho⟩ := ho
  unfold Wedge at h
  unfold MirrorPair
  rcases unit_list hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num at ho ⊢ <;> omega

lemma norm_integer {p : Leg 6} (he : outgoing p = lat x y) :
    (p.length 0)^2 = ↑(Q x y) := by
  change ‖outgoing p‖ ^ 2 = _
  rw [he,lat_sq,Q]
  push_cast
  rfl

def MirrorImage (q p : Plane) := p = q ∨ p = ortho (DihedralGroup.sr (0:ZMod 6)) q

lemma mirror_lat (a b : ℝ) : ortho (DihedralGroup.sr (0:ZMod 6)) (lat a b) = lat (a+b) (-b) := by
  let g : Physical.Group := DihedralGroup.sr 0
  have hu : lat a b = a • vertex 6 0 + b • vertex 6 1 := by
    rw [v0,v1,lat_smul,lat_smul,lat_add]
    simp
  change ortho g (lat a b) = _
  rw [hu,map_add,map_smul,map_smul,ortho_vertex,ortho_vertex,
    show perm g 0 = 0 by decide,show perm g 1 = 5 by decide,v0,v5,lat_smul,lat_smul,lat_add]
  simp

lemma MirrorPair.image {a b : ℤ} (h : MirrorPair a b x y) :
    MirrorImage (lat a b) (lat x y) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl rfl
  · right; rw [mirror_lat]; push_cast; rfl

theorem short_ray {p : Leg 6} (h : p.start = 0) (he : Enters p)
    (hb : 0 < b) (hp : Nat.Prime (radicand b)) (hg : 3 < radicand b)
    (hl : p.length 0 = √(radicand b)) :
    MirrorImage (outgoing (leg01 hb)) (outgoing p) := by
  obtain ⟨x,y,hxy,hw⟩ := wedge_coordinates h he
  have hz : Q x y = radicand b := by
    have ht := norm_integer hxy
    rw [hl,sq_sqrt (by positivity)] at ht
    exact_mod_cast ht.symm
  have hn : Q (-1-36*b) 1 = radicand b := by unfold Q radicand; push_cast; ring
  have ho := associates ⟨_,hp,hg,Or.inl rfl⟩ hz hn
  have hv := (short_options hb hw ho).image
  change MirrorImage (ray 0 1 (w01 b)) _
  rw [rayO01 hb,hxy]
  push_cast at hv
  exact hv

theorem long_ray {p : Leg 6} (h : p.start = 0) (he : Enters p)
    (hb : 0 < b) (hp : Nat.Prime (radicand b)) (hg : 3 < radicand b)
    (hl : p.length 0 = √3*√(radicand b)) :
    ∃ o : Bool, MirrorImage (incoming (leg20 hb o)) (outgoing p) := by
  obtain ⟨x,y,hxy,hw⟩ := wedge_coordinates h he
  have hz : Q x y = 3*(radicand b:ℤ) := by
    have ht := norm_integer hxy
    rw [hl,mul_pow,sq_sqrt (by norm_num),sq_sqrt (by positivity)] at ht
    exact_mod_cast ht.symm
  have hn : Q (-1-72*b) (2+36*b) = 3*(radicand b:ℤ) := by unfold Q radicand; push_cast; ring
  have ho := associates ⟨_,hp,hg,Or.inr rfl⟩ hz hn
  rcases long_options hb hw ho with hv|hv
  · refine ⟨true,?_⟩
    change MirrorImage (ray 0 2 ((w20 b true).reverse)) _
    rw [rayI20 hb,hxy]
    have hm := hv.image
    push_cast at hm
    exact hm
  · refine ⟨false,?_⟩
    change MirrorImage (ray 0 2 ((w20 b false).reverse)) _
    rw [rayIalt hb,hxy]
    have hm := hv.image
    push_cast at hm
    exact hm

end Polygon.Hexagon.Packet
