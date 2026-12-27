import Polygon.OrbitRouteMovingCommute
import Polygon.OrbitRouteLiftedPhases

/-! # The physical gate in every flat chart of a retained ray -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric MeasureTheory OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Tail Shear.Billiard
open scoped SchwartzMap

namespace Coherent.Moving

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {A : Layout n} {z : space n} {h r : ℝ} {S : Set 𝓢(Plane,ℂ)}

/-- Zero extension after restriction. A chart at a wall also subtracts
the reflected packet. -/
def fold (V : Region) (z : space n) : Option (Fin n) → Operators Ambient
  | none => (Charts.mask (interior V.pts) isOpen_interior.measurableSet).multiplier
  | some i => V.oddPart (Shear.Path.mirrorIso z i)

def diskChart (z : space n) (K : Body) (x : Plane) (l : ℝ) : Option (Fin n) → Prop
  | none => ball x l ⊆ interior K.pts
  | some j => ∃ p ∈ edge z j, p ∈ ball x l ∧
      ∀ y ∈ ball x l,
        (y ∈ K.pts ↔ face z j y ≤ 1) ∧
        (y ∈ interior K.pts ↔ face z j y < 1) ∧
        (reflectSide j z y ∈ interior K.pts ↔ 1 < face z j y) ∧
        (y ∈ frontier K.pts → y ∈ edge z j ∧ reflectSide j z y = y)

lemma chart_of_flat {K : Body} {x : Plane} {l : ℝ} (hf : FlatDisk z K x l) :
    ∃ i, diskChart z K x l i := by
  rcases hf with he|⟨i,p,he,hp,hu⟩
  · exact ⟨none,he⟩
  refine ⟨some i,p,he,hp,fun y hy => ?_⟩
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := hu y hy
  exact ⟨h₁,h₂,h₃,h₄⟩

lemma chart_even {K : Body} {x : Plane} {l : ℝ} {i : Fin n}
    (hf : diskChart z K x l (some i))
    (G : EvenFamily hn hR A) (hd : 4*l ≤ G.radius)
    (he : ∀ (j : Fin n) (x : Plane), dist x (reflectSide j z x) ≤ G.radius →
      ∀ u, (G.m z u).f (reflectSide j z x) = (G.m z u).f x)
    (p : Plane) (hp : dist (Shear.Path.mirrorIso z i p) x < l) (u : Fin A.count) :
    (G.m z u).f p = (G.m z u).f (Shear.Path.mirrorIso z i p) := by
  obtain ⟨y,hy,hxy,_⟩ := hf
  change dist (reflectSide i z p) x < l at hp
  have hs : dist p (reflectSide i z p) ≤ G.radius := by
    have hm := arena_mirror_dist hy p
    linarith [mem_ball.mp hxy,dist_triangle p y (reflectSide i z p),
      dist_triangle (reflectSide i z p) x y,dist_comm x y,dist_comm y (reflectSide i z p)]
  exact (he i p hs u).symm

lemma narrow_chart (m : ℕ) (b : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 4 * (b*h^angleExponent m) ≤ d := by
  have ha : 0 < angleExponent m := by
    unfold angleExponent
    rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have ht : Tendsto (fun h : ℝ => 4*(b*h^angleExponent m)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const (q:=angleExponent m) ha.le).continuousWithinAt
      (s:=Ioi (0:ℝ)) (x:=0)
    simpa [Real.zero_rpow ha.ne'] using (hc.tendsto.const_mul b).const_mul 4
  exact (ht.eventually (gt_mem_nhds hd)).mono fun _ h => h.le

def PassesGate (G : EvenFamily hn hR A) (z : space n) (x : Plane)
    (i : Option (Fin n)) (h : ℝ) (S T : Set 𝓢(Plane,ℂ)) (C q : ℝ) :=
  ∀ (hh : h ∈ Ioc (0:ℝ) 1) (g : 𝓢(Plane,ℂ)), g ∈ S → ∀ u : Fin A.count,
    ∃ f ∈ T, ∀ (ξ : Plane) (V : Region),
      ‖(G.m z u).multiplier (fold V z i (packet g hh.1 x ξ)) -
        fold V z i (packet f hh.1 x ξ)‖ ≤ C*h^q

theorem uniform_gate (G : EvenFamily hn hR A) (ha : A.Smooth)
    (hs : Bornology.IsVonNBounded ℂ S) (m : ℕ) (hr : 0 < r) (q : ℝ) :
    ∃ (T : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ T ∧ 0 ≤ M ∧
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ closedBall (0:space n) d,
        ∀ (K : Body) (x : Plane) (i : Option (Fin n)),
        diskChart z K x (r*h^angleExponent m) i → PassesGate G z x i h S T M q := by
  obtain ⟨B,hB,hg⟩ := G.gates ha
  obtain ⟨M,hM,hm⟩ := GateMask.odd_packet hs m hr q
  refine ⟨GateMask.family B S,M,GateMask.family_bounded hB hs,hM,?_⟩
  obtain ⟨d,hd',hb⟩ := nhds_basis_closedBall.mem_iff.mp (hg.and G.even)
  refine ⟨d,hd',?_⟩
  filter_upwards [narrow_chart m r G.pos] with h hd z hzz K x i hi hh g hg' u
  obtain ⟨hz,he⟩ := hb hzz
  obtain ⟨F,hF⟩ := hz u
  refine ⟨F.apply hh x g,F.mem_family hh x g hg',fun ξ V => ?_⟩
  rw [← hF]
  cases i with
  | none =>
    rw [F.packet_eq hh x g ξ,fold,mask_exchange F.filter,sub_self,norm_zero]
    exact mul_nonneg hM (Real.rpow_nonneg hh.1.le _)
  | some j =>
    refine hm g hg' h hh x ξ V _ F ?_
    intro p hp
    rw [hF]
    exact chart_even hi G hd he p hp u

end Coherent.Moving
end Polygon.Transfer.NormalForm.Sectors

