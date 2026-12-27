import Polygon.OrbitUnfoldSwap

/-! # Simultaneous relabelling of the incoming and outgoing direct factors -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}
open CornerPlan Mesh
open scoped Fin.CommRing
variable {U : Finset (Fin (S.degree+1))}
abbrev leg (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) :=
  beams (Y.A.edge ∘ w) (elapsed P S) X

structure Walls (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (m : Fin (S.degree+1) → Option (Fin n)) : Prop where
  endpoints : ∀ j, Endpoints R (leg Y S w X j)
  hit : ∀ j i, m j = some i → X j ∈ edge 0 i
  prior : ∀ j i, m (previous j) = some i → ∃ b, i = Wall.side (Y.A.edge (w j)) b
  last : ∀ j i, m j = some i → ∃ b, i = Wall.side (Y.A.edge (w j)) b
  clear : ∀ j, j ∉ J → m (previous j) = none ∧ m j = none

lemma choose_contact {x : Plane} (i : Fin n) (j : Fin (S.degree+1))
    (hU : U ∈ (Seam.seams m).powerset)
    (h : ∀ a, m j = some a → x ∈ edge (0:space n) a ∧ ∃ b, a = Wall.side i b) :
    ∃ b, contact i x b ∧ parity b = token U j ∧
      (j ∉ U → b = none) ∧ ∀ z y, Seam.move z m U j y = act z i y b := by
  by_cases hj : j ∈ U
  · have he := (Finset.mem_filter.mp (Finset.mem_powerset.mp hU hj)).2
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp he
    obtain ⟨hp,b,rfl⟩ := h a ha
    refine ⟨some b,?_,by simp [parity,token,hj],fun h => (h hj).elim,?_⟩
    · intro c hc
      cases hc
      exact hp
    · intro z y
      rw [Seam.move,if_pos hj,ha]
      rfl
  refine ⟨none,by simp [contact],by simp [parity,token,hj],fun _ => rfl,?_⟩
  intro z y
  rw [Seam.move,if_neg hj]
  rfl

structure Change (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (m : Fin (S.degree+1) → Option (Fin n)) (U : Finset (Fin (S.degree+1))) where
  perm : Fin (S.degree+1) → Beam.Image ≃ Beam.Image
  member : ∀ j a, a ∈ Beam.labels (leg Y S w X) J j → perm j a ∈ Beam.labels (leg Y S w X) J j
  unchanged : ∀ j, j ∉ J → ∀ z y, Seam.move z m U (previous j) y = y ∧ Seam.move z m U j y = y
  sign : ∀ j a, Beam.sign (perm j a) = token U (previous j) * token U j * Beam.sign a
  trail_eq : ∀ j ∈ J, ∀ a ∈ (leg Y S w X j).images, ∀ z x y,
    trail (Y.A.edge (w j)) z (Seam.move z m U (previous j) x) (Seam.move z m U j y)
      (perm j a).1 (perm j a).2 = trail (Y.A.edge (w j)) z x y a.1 a.2

theorem Walls.change (H : Walls Y S w X J m) (hU : U ∈ (Seam.seams m).powerset) :
    Nonempty (Change Y S w X J m U) := by
  choose a ha sa na ea using fun j =>
    choose_contact (x:=X (previous j)) (Y.A.edge (w j)) (previous j) hU
      (fun i hi => ⟨H.hit _ i hi,H.prior j i hi⟩)
  choose b hb sb nb eb using fun j =>
    choose_contact (x:=X j) (Y.A.edge (w j)) j hU
      (fun i hi => ⟨H.hit _ i hi,H.last j i hi⟩)
  have hn (j) (hj : j ∉ J) : a j = none ∧ b j = none := by
    have h (k) (hk : m k = none) : k ∉ U :=
      fun h => (Finset.mem_filter.mp (Finset.mem_powerset.mp hU h)).2 hk
    exact ⟨na j (h _ (H.clear _ hj).1),nb j (h _ (H.clear _ hj).2)⟩
  refine ⟨⟨fun j => swap (a j) (b j),?_,?_,?_,?_⟩⟩
  · intro j u hu
    by_cases hj : j ∈ J
    · rw [Beam.labels,if_pos hj] at hu ⊢
      exact ((H.endpoints j).swap_spec (ha j) (hb j) hu 0 0 0).1
    rw [(hn j hj).1,(hn j hj).2]
    exact hu
  · intro j hj z y
    rw [ea j,eb j,(hn j hj).1,(hn j hj).2]
    exact ⟨rfl,rfl⟩
  · intro j u
    rw [swap_sign,sa,sb]
  · intro j _ u hu z x y
    rw [ea j,eb j]
    exact ((H.endpoints j).swap_spec (ha j) (hb j) hu z x y).2

end Polygon.Transfer.NormalForm.Sectors.Unfold
