import Polygon.OrbitWordParamConePolar
import Polygon.OrbitShearPathIso

/-! # Physical reflections in the polar frame used by the two-sheet kernel -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors

open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Tangential
open Hexagon.Packet.Spectral
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}

theorem eventually_obtuse (h₅ : 5 ≤ n) :
    ∀ᶠ z in 𝓝 (0 : space n), ∀ i, Tail.Fan.delta z i ∈ Ioo 0 (π/2) := by
  apply eventually_all.mpr
  intro i
  have hn : 3 ≤ n := by omega
  apply (delta_continuous hn i).eventually
  apply isOpen_Ioo.mem_nhds
  change Tail.Fan.delta (0 : space n) i ∈ Ioo 0 (π/2)
  rw [delta_zero hn,turn]
  have h₄ : (4:ℝ) < n := by exact_mod_cast (show 4 < n by omega)
  exact ⟨by positivity,(div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by nlinarith [pi_pos])⟩

lemma polar_unique (δ : ℝ) {p q : Plane} (hf : face δ p = face δ q)
    (ht : tangent δ p = tangent δ q) : p = q := by
  have h := frame_norm δ (p-q)
  rw [map_sub,map_sub,ht,hf,sub_self,sub_self] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith

lemma reflect_components (G : Tail.Fan.NormalData K z) (i : Fin n) (p q : Plane)
    (hq : face (theta z i) q = face (theta z i) (point i z)) :
    face (theta z i) (reflectSide i z p - q) = -face (theta z i) (p-q) ∧
    tangent (theta z i) (reflectSide i z p - q) = tangent (theta z i) (p-q) := by
  have hf : face (theta z i) (movedSide i z) = 0 := chord_face G i
  have ht : tangent (theta z i) (movedSide i z) = ‖movedSide i z‖ := chord_tangent G i
  have hp : 0 < ‖movedSide i z‖ :=
    (G.side_pos i).trans_eq ((G.length i).symm.trans (chord_tangent G i))
  rw [reflectSide,frame_pair (theta z i),hf,ht]
  simp only [map_sub,map_add,map_smul,smul_eq_mul,hf,ht,hq]
  constructor
  · ring
  · have hne := hp.ne'
    field_simp
    ring

lemma polar_mirror (G : Tail.Fan.NormalData K z) {a δ α R : ℝ} {p q : Plane} (i : Fin n)
    (hq : face (theta z i) q = face (theta z i) (point i z))
    (hd : a + δ = theta z i ∨ a + δ = theta z i + 2*π)
    (hp : Region.polarFrame a q p = Sector.point α R) :
    Region.polarFrame a q (reflectSide i z p) = Sector.point (-2*δ-α) R := by
  have hf (y) : face δ (Region.polarFrame a q y) = face (theta z i) (y-q) := by
    rw [Region.polarFrame,Region.face_frame]
    rcases hd with he|he
    · rw [he]
    rw [he]
    simp [face]
  have ht (y) : tangent δ (Region.polarFrame a q y) = tangent (theta z i) (y-q) := by
    rw [tangent,tangent,Region.polarFrame,Region.face_frame,←add_assoc]
    rcases hd with he|he
    · rw [he]
    rw [he,add_right_comm]
    simp [face]
  apply polar_unique δ
  · rw [hf,(reflect_components G i p q hq).1,← hf,hp,Sector.face_point,Sector.face_point,
      show δ + (-2*δ-α) = -(δ+α) by ring,sin_neg]
    ring
  · rw [ht,(reflect_components G i p q hq).2,← ht,hp,tangent,Sector.face_point,Sector.face_point,
      show δ + π/2 + α = (δ+α) + π/2 by ring,
      show δ + π/2 + (-2*δ-α) = -(δ+α)+π/2 by ring,sin_add_pi_div_two,sin_add_pi_div_two,cos_neg]

end Polygon.Transfer.NormalForm.Sectors
