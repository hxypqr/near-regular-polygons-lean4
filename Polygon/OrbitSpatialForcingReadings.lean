import Polygon.OrbitSpatialForcingContact

/-! # Consistent signed views along a complete finite itinerary -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}


/-- The choices outside the interval are deliberately left arbitrary. -/
structure Readings (z : space n) (K : Body) (p v : Plane) (T R : ℝ) where
  word : ℝ → List (Fin n)
  point : ℝ → Plane
  dir : ℝ → Plane
  wall : ℝ → Option (Fin n)
  flight : ∀ s ∈ Icc (0:ℝ) T, PhysicalSweep z K p v s (word s) (point s) (dir s)
  chart : ∀ s ∈ Icc (0:ℝ) T, diskChart z K (point s) R (wall s)

namespace Readings

theorem of_flat (hf : ∀ s ∈ Icc (0:ℝ) T, ∃ l q e, PhysicalSweep z K p v s l q e ∧
    FlatDisk z K q R) : Nonempty (Readings z K p v T R) := by
  choose! w y d hw hd using hf
  choose! i hi using fun s hs => chart_of_flat (hd s hs)
  exact ⟨⟨w,y,d,i,hw,hi⟩⟩

def clock (T s : ℝ) := max 0 (min s T)

lemma clock_in (ht : t ∈ Icc (0:ℝ) T) : clock T t = t :=
  (congrArg (max 0) (min_eq_left ht.2)).trans (max_eq_right ht.1)

lemma clock_near (ht : t ∈ Icc (0:ℝ) T) :
    ∀ᶠ s in 𝓝 t, s ∉ Icc (0:ℝ) T → clock T s = t := by
  by_cases he : t = 0
  · subst t
    by_cases hh : T = 0
    · exact Eventually.of_forall fun s _ => max_eq_left (by rw [hh];exact min_le_right _ _)
    filter_upwards [eventually_le_nhds (lt_of_le_of_ne ht.2 (Ne.symm hh))] with s hs he
    have hu : s ≤ 0 := le_of_not_gt fun h => he ⟨h.le,hs⟩
    exact max_eq_left ((min_le_left s T).trans hu)
  have h₀ := lt_of_le_of_ne ht.1 (Ne.symm he)
  rcases ht.2.eq_or_lt with rfl|hu
  · filter_upwards [eventually_ge_nhds h₀] with s hs he
    have hv : t ≤ s := le_of_not_gt fun h => he ⟨hs,h.le⟩
    rw [clock,min_eq_right hv,max_eq_right h₀.le]
  filter_upwards [Icc_mem_nhds h₀ hu] with s hs he
  exact (he hs).elim

variable (D : Readings z K p v T R)

def read (c : List (Fin n)) (u : ℝ → Ambient) (s : ℝ) :=
  view K z (c++D.word (clock T s)) (D.wall (clock T s)) (u s)

theorem read_eq (ht : t ∈ Icc (0:ℝ) T) (c : List (Fin n)) (u : ℝ → Ambient) :
    D.read c u t = view K z (c++D.word t) (D.wall t) (u t) := by
  rw [read,clock_in ht]

theorem read_match (H : Arena z K) (J : Lift z K x ξ c p v)
    (ht : t ∈ Icc (0:ℝ) T) (hw : PhysicalSweep z K p v t w y d)
    (hi : diskChart z K y R i) (hr : 0 < r) (hR : r ≤ R)
    (hf : ∀ᵐ q ∂volume, (u t) q ≠ 0 → dist q (center x ξ t) < r) :
    D.read c u t = view K z (c++w) i (u t) := by
  rw [D.read_eq ht]
  exact view_match H J (D.flight t ht) hw (D.chart t ht) hi hr
    (by simpa using hR) (by simpa using hR) hf

end Readings
end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
