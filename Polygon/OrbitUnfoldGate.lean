import Polygon.OrbitUnfoldPaths
import Polygon.OrbitActualInterpolation
import Polygon.OrbitSeamIntegral

/-! # Even continuation of the actual moving masks

The radius of evenness can be smaller than the cell. Fold the exterior
onto the interior separately for every cut. Coincidence on a neighborhood
of the moving wall gives joint smoothness there. -/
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

variable (F : Mobile Y Z)

def foldSite (z : space n) (y : Plane) : Option (Fin n) → Plane
  | none => y
  | some i => if Shear.Billiard.face z i y ≤ 1 then y else reflectSide i z y

def gate (w : Y.SlotWord S) (m : Fin (S.degree+1) → Option (Fin n))
    (z : space n) (y : Fin (S.degree+1) → Plane) : ℂ :=
  ∏ i, (F.G.m z (w i)).f (foldSite z (y i) (m i))

lemma gate_inside (H : Arena z K) (w : Y.SlotWord S)
    (m : Fin (S.degree+1) → Option (Fin n)) {v : CycleSpace S.degree}
    (hv : v ∈ Seam.physical K S.degree) :
    gate F w m z v.1 = (F.G.layout z).spatialWeight w v.1 := by
  apply Finset.prod_congr rfl
  intro j _
  change (F.G.m z (w j)).f _ = (F.G.m z (w j)).f (v.1 j)
  cases hm : m j with
  | none => rfl
  | some i => rw [foldSite,if_pos ((H.inside _).mp (interior_subset (hv j)) i)]

lemma foldSite_mirror (H : Arena z K) {p : Plane} (hp : p ∈ edge z i)
    (y : Plane) (hfix : Shear.Billiard.face z i y = 1 → reflectSide i z y = y) :
    foldSite z (reflectSide i z y) (some i) = foldSite z y (some i) := by
  rw [foldSite,foldSite,H.mirror_face hp,twice]
  split_ifs <;> first | rfl | exact hfix (by linarith) | exfalso; linarith

lemma gate_reflect (H : Arena z K) (hc : ∀ j, diskChart z K (X j) d (m j))
    (w : Y.SlotWord S) (U : Finset (Fin (S.degree+1))) {v : CycleSpace S.degree}
    (hv : v ∈ Seam.physical K S.degree) :
    gate F w m z (Seam.reflect z m U v).1 = (F.G.layout z).spatialWeight w v.1 := by
  rw [← gate_inside F H w m hv]
  apply Finset.prod_congr rfl
  intro j _
  suffices h : foldSite z (Seam.move z m U j (v.1 j)) (m j) =
      foldSite z (v.1 j) (m j) by exact congrArg _ h
  specialize hc j
  rw [Seam.move]
  split
  · cases hm : m j with
    | none => rfl
    | some i =>
      rw [hm] at hc
      obtain ⟨p,hp,_⟩ := hc
      apply foldSite_mirror H hp
      intro he
      have ht := (H.strict _).mp (hv j) i
      exact (ht.ne he).elim
  rfl

lemma gate_active (hz : F.Ready z) {v : Fin (S.degree+1) → Plane}
    (hg : gate F w m z v ≠ 0) (j : Fin (S.degree+1)) :
    foldSite z (v j) (m j) ∈ Y.A.supports (w j) := by
  have he := (Finset.prod_ne_zero_iff.mp hg) j (Finset.mem_univ _)
  exact hz.support _ (subset_tsupport _ he)

lemma mirror_close (hn : 3 ≤ n) (i : Fin n) (x : Plane) (hx : x ∈ edge 0 i)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (0:space n), dist (reflectSide i z x) x < r := by
  have hc : ContinuousAt (fun z : space n => reflectSide i z x) 0 := by
    have h := (iso_joint hn x x [i]).continuousAt
    exact h.comp (f:=fun z : space n => (z,x,x)) (x:=0) (by fun_prop)
  have ht := hc.tendsto
  simp only [reflect_fixed hx] at ht
  exact ht.eventually (Metric.ball_mem_nhds x hr)

lemma gate_support {r : ℝ} (hr : 0 < r)
    (hs : ∀ j, Y.A.supports (w j) ⊆ closedBall (X j) d) (hd : d ≤ r/2)
    (hm : ∀ j i, m j = some i → X j ∈ edge 0 i) :
    ∀ᶠ z in 𝓝 (0:space n), ∀ v, gate F w m z v ≠ 0 → ∀ j, v j ∈ ball (X j) r := by
  have ha : ∀ᶠ z in 𝓝 (0:space n), ∀ j i, m j = some i →
      dist (reflectSide i z (X j)) (X j) < r/2 := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    by_cases he : m j = some i
    · filter_upwards [mirror_close hn i _ (hm j i he) (half_pos hr)] with z hz _ using hz
    exact Eventually.of_forall fun _ h => (he h).elim
  filter_upwards [F.ready,ha] with z hz hu v hv j
  have hj := mem_closedBall.mp (hs j (gate_active F hz hv j))
  rw [mem_ball]
  cases he : m j with
  | none => rw [he,foldSite] at hj; linarith
  | some i =>
    rw [he,foldSite] at hj
    split at hj
    · linarith
    have heq : dist (reflectSide i z (v j)) (reflectSide i z (X j)) = dist (v j) (X j) :=
      (Path.mirrorIso z i).dist_eq _ _
    linarith [dist_triangle (reflectSide i z (v j)) (X j) (reflectSide i z (X j)),
      hu j i he, dist_comm (X j) (reflectSide i z (X j))]

end Polygon.Transfer.NormalForm.Sectors.Unfold
