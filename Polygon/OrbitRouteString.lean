import Polygon.OrbitRouteTrace
import Polygon.OrbitRouteArrival

/-! # From a string of sampled arrivals to one complete diffraction leg

The string has r direct links and r+1 samples. Its first and last
samples abut the two tip fronts. The case r=0 allows those fronts
to be consecutive. Only samples lying on a tip are excluded. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard
open Cone Cone.Slab
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P}

structure StringPath (Y : Mesh P) where
  r : ℕ
  sample : ℕ → Plane
  patch : ℕ → Fin Y.A.count
  sheet : ℕ → Bool
  index : ℕ → ℤ

namespace StringPath
variable (s : StringPath Y) (a b : Fin n)

def word (i : ℕ) :=
  flightWord (Y.A.edge (s.patch i)) (s.sheet i) (s.index i)

def behind : ℕ → Plane
  | 0 => tip a
  | i+1 => Path.iso 0 (s.word i).reverse (s.sample i)

def ahead (i : ℕ) :=
  if i < s.r then Path.iso 0 (s.word i) (s.sample (i+1)) else tip b

def entry := dist (s.sample 0) (tip a)
def leave := dist (s.sample s.r) (tip b)
def time := s.entry a + s.r * P.t + s.leave b

structure Valid : Prop where
  inside : ∀ i ≤ s.r, s.sample i ∈ (body hn hR 0).pts
  avoids : ∀ i ≤ s.r, ∀ j : Fin n, s.sample i ≠ tip j
  support : ∀ i < s.r, s.sample (i+1) ∈ Y.A.supports (s.patch i)
  speed : ∀ i < s.r, dist (s.sample i) (s.sample (i+1)) ≤ P.t
  arrival : ∀ i < s.r, s.index i ∈ arrivals
    (readings (Y.A.edge (s.patch i)) (s.sample i) (s.sample (i+1)) 0 (s.sheet i)) P.t

def Stationary :=
  ∀ i ≤ s.r, CriticalAt (body hn hR 0) (broken (s.behind a i) (s.ahead b i)) (s.sample i)

variable {s a b}
theorem Valid.prefix (h : s.Valid) (h₅ : 5 ≤ n) (hε : Y.ε ≤ P.radius)
    (hc : s.Stationary a b) (k : ℕ) (hk : k ≤ s.r) :
    ContactArc (0:space n) (body hn hR 0) (tip a) (s.sample 0)
      (s.behind a k) (s.sample k) (1+k) (s.entry a + k * P.t) := by
  induction k with
  | zero =>
    simp only [behind,entry,Nat.cast_zero,zero_mul,add_zero]
    exact .free _ _ (h.avoids 0 hk a).symm
  | succ k ih =>
    have hl : k < s.r := hk
    have he := (Y.arrival_arc h₅ hε (s.patch k) (h.inside k hl.le)
      (h.inside _ hk) (h.avoids k hl.le _) (h.avoids _ hk _)
      (h.support k hl) (h.speed k hl) (h.arrival k hl)).2
    have hd := hc k hl.le
    rw [ahead,if_pos hl] at hd
    have hj := (ih hl.le).join he (h.inside k hl.le) (h.avoids k hl.le) hd
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc (s.entry a)]
    exact hj

theorem Valid.arc (h : s.Valid) (h₅ : 5 ≤ n) (hε : Y.ε ≤ P.radius)
    (hc : s.Stationary a b) :
    ContactArc (0:space n) (body hn hR 0) (tip a) (s.sample 0)
      (s.sample s.r) (tip b) (1+s.r+1) (s.time a b) := by
  have hd := hc s.r le_rfl
  rw [ahead,if_neg (lt_irrefl _)] at hd
  rw [time,leave,dist_comm (s.sample s.r)]
  exact (h.prefix h₅ hε hc s.r le_rfl).join (.free _ _ (h.avoids s.r le_rfl b))
    (h.inside s.r le_rfl) (h.avoids s.r le_rfl) hd

theorem Valid.record (h : s.Valid) (h₅ : 5 ≤ n) (hε : Y.ε ≤ P.radius)
    (hc : s.Stationary a b) :
    ∃ w : List (Fin n), w.length + 1 ≤ 3*(1+s.r+1) ∧
      ArmRecord a b (s.sample 0) (s.sample s.r) (s.time a b) w := by
  exact (h.arc h₅ hε hc).record (Billiard.nearby hn hR).self_of_nhds
    (Tail.Fan.normal_data hn hR).self_of_nhds

end StringPath
end Polygon.Transfer.NormalForm.Sectors
