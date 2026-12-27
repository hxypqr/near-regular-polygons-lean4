import Polygon.OrbitSpatialReduction

/-! # One spatial partition that accommodates both time lengths -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}



theorem split_double (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ P.t + P.t < P.radius ∧
      P.t ∉ tipTimes N := by
  let B := (tipTimes N).erase 0
  have ho : IsOpen ((↑B : Set ℝ)ᶜ) := B.finite_toSet.isClosed.isOpen_compl
  have hz : (0:ℝ) ∈ ((↑B : Set ℝ)ᶜ) := Finset.notMem_erase 0 _
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  obtain ⟨P,hp⟩ := subdivisions h₅ hn hR hL (lt_min hδ hd)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
  let Q : Subdivision hn hR L := {
    P with
    n := 2*P.n+1
    steps := by linarith [P.steps]
    t := P.t/2
    pos := half_pos P.pos
    short := (half_lt_self P.pos).trans P.short
    duration := by push_cast; linarith [P.duration] }
  have he : Q.t + Q.t = P.t := add_halves _
  refine ⟨Q,by rw [he]; exact h₁,by rw [he]; exact P.short,?_⟩
  intro ht
  refine h (a:=Q.t) ?_ (Finset.mem_erase.mpr ⟨Q.pos.ne',ht⟩)
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos Q.pos]
  exact (half_lt_self P.pos).trans h₂

theorem double_meshes (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ η : ℝ, 0 < η → ∃ (Y : Mesh P) (Z : Slab), 4 * Y.ε ≤ r ∧ Y.ε < η ∧
        Y.ClearMesh r ∧ Z.Supported ∧ Confined Y.A P.radius (P.t+P.t) Z ∧
        P.t-η < Y.W.lo ∧ Y.W.hi < P.t+η ∧ P.t+P.t-η < Z.lo ∧ Z.hi < P.t+P.t+η := by
  obtain ⟨P,hp,hs,ht⟩ := split_double h₅ hn hR hL hδ
  obtain ⟨r,hr,he⟩ := P.clear_localize h₅ ht
  refine ⟨P,hp,r,hr,fun η hη => ?_⟩
  obtain ⟨Y,hY,hl,hh,hc,_⟩ := he (fun _ (_ : Unit) => univ)
    (fun _ _ => isOpen_univ) (fun _ _ _ _ _ => ⟨(),mem_univ _⟩)
    (lt_min hη (by positivity : 0 < r/4))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hY
  obtain ⟨Z,hZ,h₃,h₄,h₅⟩ := narrow Y.fine.smooth (add_pos P.pos P.pos) hs hη
  exact ⟨Y,Z,by linarith,h₁,hc,hZ,h₅,by linarith,by linarith,h₃,h₄⟩

end Polygon.Transfer.NormalForm.Sectors
