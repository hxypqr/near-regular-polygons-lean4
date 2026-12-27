import Polygon.OrbitShearSectorAngles

/-! # Each crossed wall is a forward incident side -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real OrbitMark Billiard RegularTiles
variable {n j : ℕ} [NeZero n] {K : Body} {i k : Fin n} {a : Bool} {F : Room} {s : ℝ}

def incident (i k : Fin n) (t : ℝ) :=
  (k = i ∧ t = 0) ∨ (k = i-1 ∧ t = wedge n)

lemma upper_side (hn : 5 ≤ n) (i : Fin n) :
    turn (wedge n) (side i) = -side (i-1) := by
  have he := side_next hn (i-1)
  rw [sub_add_cancel] at he
  rw [he,turn_comp,show wedge n + 2*Twist.angle n = π by unfold wedge Twist.angle;ring]
  simp [turn,rot_apply]

lemma incident.range (hn : 5 ≤ n) {t : ℝ} (h : incident i k t) :
    t ∈ Set.Icc (0:ℝ) (wedge n) := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨by first | exact (wedge_pos hn).le | exact le_rfl,
    by first | exact (wedge_pos hn).le | exact le_rfl⟩

lemma hor (hn : 5 ≤ n) (h : Has n j a F) (x y : ℝ) :
    inner ℝ F.X (F.speed x y) = x := by
  obtain ⟨hx,_,he⟩ := h.ortho hn
  simp [Room.speed,inner_add_right,real_inner_smul_right,hx,he]

lemma forward_speed (hn : 5 ≤ n) (h : Has n j a F) {x y t l : ℝ}
    (hx : 0 < x) (hl : 0 < l) (he : F.speed x y = l • turn t (side i)) :
    Forward i F.X t := by
  have hh := hor hn h x y
  rw [he,real_inner_smul_right] at hh
  exact pos_of_mul_pos_right (hh.symm ▸ hx : 0 < l * _) hl.le

lemma first_wall (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (h : Has n j a F) (hs : switch s) (he : FirstEdge n j a F i k s) :
    ∃ t, incident i k t ∧ Forward i F.X t := by
  obtain ⟨h₀,hh⟩ := he
  rw [Room.wall,zero_mul,sub_zero,one_mul,zero_mul,add_zero,point_zero] at h₀
  let p := F.locate 0 (s*half n j a)
  let q := F.locate (width n j) (s*half n j (!a))
  have hp : p = vertex n i := h₀
  have hx : 0 < inner ℝ F.X (q-p) := by
    have hm : q-p = F.speed (width n j) (s*half n j (!a)-s*half n j a) := by
      unfold q p Room.locate Room.speed
      module
    rw [hm,hor hn h]
    exact h.positive
  have hm := hh (1/2) (by norm_num) (by norm_num)
  rw [Room.wall_endpoints] at hm
  have hi (l : Fin n) (h₁ : p = vertex n l) (h₂ : q = vertex n (l+1)) : k = l := by
    have hl : (1-1/2:ℝ) • p + (1/2:ℝ) • q ∈ Billiard.edge 0 l := by
      refine ⟨1-1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      rw [point_zero,point_zero,h₁,h₂]
    exact H.table.unique hm hl
  have hinj : Function.Injective (vertex n) := by
    intro i k h'
    apply H.injective
    change point i 0 = point k 0
    rwa [point_zero,point_zero]
  obtain ⟨l,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ : Rim n p q := h.rim hn hs
  · have hv := hinj (hp.symm.trans h₁)
    refine ⟨0,.inl ⟨(hi l h₁ h₂).trans hv.symm,rfl⟩,?_⟩
    rw [h₁,h₂] at hx
    simpa [Forward,hv,turn,rot_apply,side] using hx
  · have hv := hinj (hp.symm.trans h₁)
    have hk : k = l := by
      have hl : (1-1/2:ℝ) • p + (1/2:ℝ) • q ∈ Billiard.edge 0 l := by
        refine ⟨1/2,1-1/2,by norm_num,by norm_num,by norm_num,?_⟩
        rw [point_zero,point_zero,h₁,h₂,add_comm]
      exact H.table.unique hm hl
    refine ⟨wedge n,.inr ⟨by rw [hk,hv,add_sub_cancel_right],rfl⟩,?_⟩
    rw [h₁,h₂] at hx
    rwa [Forward,upper_side hn,hv,add_sub_cancel_right,side,neg_sub]

end Polygon.Transfer.Shear.Axis.Strips.Sector

