import Polygon.OrbitRouteString

/-! # Selected circuits from the time mesh

At each tip the two adjacent radial times sum to one mesh step.
Counting the steps then recovers the total length. This identifies
every stationary cycle with the critical number of tip visits. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis
variable {n m k r : ℕ} [NeZero n] [NeZero r] [NeZero m] {R : Body}
    {hn : 3 ≤ n} {hR : Regular n R} {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P}

structure SampledCycle (a : Fin r → Fin n) (s : Fin r → StringPath Y) : Prop where
  size : (∑ i, ((s i).r + 1)) = P.n + 1
  corner : ∀ i, (s i).leave (a (i+1)) + (s (i+1)).entry (a (i+1)) = P.t
  valid : ∀ i, (s i).Valid
  stationary : ∀ i, (s i).Stationary (a i) (a (i+1))

namespace SampledCycle
variable {a : Fin r → Fin n} {s : Fin r → StringPath Y}

theorem duration (c : SampledCycle a s) :
    (∑ i, (s i).time (a i) (a (i+1))) = L := by
  have he : (∑ i, (s (i+1)).entry (a (i+1))) = ∑ i, (s i).entry (a i) :=
    Equiv.sum_comp (Equiv.addRight (1:Fin r)) (fun i => (s i).entry (a i))
  have hc := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => c.corner i)
  rw [Finset.sum_add_distrib,he] at hc
  have ht : (∑ i, (((s i).r : ℝ)+1)) = (P.n:ℝ)+1 := by exact_mod_cast c.size
  simp only [StringPath.time,Finset.sum_add_distrib,←Finset.sum_mul]
  rw [Finset.sum_add_distrib] at ht
  have hx := congrArg (fun v : ℝ => v * P.t) ht
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hc hx
  linarith [P.duration]

theorem arcs (c : SampledCycle a s) (h₅ : 5 ≤ n) (hε : Y.ε ≤ P.radius) (i : Fin r) :
    ContactArc (0:space n) R (tip (a i)) ((s i).sample 0)
      ((s i).sample (s i).r) (tip (a (i+1))) (1+(s i).r+1) ((s i).time (a i) (a (i+1))) := by
  have h := (c.valid i).arc h₅ hε (c.stationary i)
  rwa [regular_zero hn hR] at h

variable {h₅ : 5 ≤ n} {S : Shear.Selection n (canonical h₅).available (Fin m)}
    {O : Fin k → Order n m (Fin m)} (I : IsolatedWindow h₅ hR S O)
    {P' : Subdivision hn hR (∑ j, S.length j)} {Y' : Mesh P'}

include I in
theorem count {p : Fin r → StringPath Y'} (c : SampledCycle a p)
    (hε : Y'.ε ≤ P'.radius) : m ≤ r := by
  apply I.count (a:=a) (b:=fun i => a (i+1)) (c.arcs h₅ hε)
  rw [c.duration,sub_self,abs_zero]
  exact I.positive

include I in
theorem identify (hm : 3 ≤ m) (hk : 0 < k) (hg : ∀ i, (O i).legal S.F)
    {b : Fin m → Fin n} {p : Fin m → StringPath Y'} (c : SampledCycle b p)
    (hε : Y'.ε ≤ P'.radius) :
    let B := Order.family O S h₅ hm hk hg
    let x := fun i => (p i).sample 0
    let y := fun i => (p i).sample (p i).r
    let t := fun i => (p i).time (b i) (b (i+1))
    ∃ (w : Fin m → List (Fin n)) (l : Fin k),
      (∀ i, (w i).length + 1 ≤ 3*(1+(p i).r+1)) ∧
      (∀ i, ExactArm (b i) (b (i+1)) (x i) (y i) (t i) (w i) ((B.circuits l).legs i)) ∧
      B.length l = ArmRecord.phaseLength b w ∧
      B.first l = ArmRecord.first b w ∧ B.W l = ArmRecord.weight b x y t w := by
  let B := Order.family O S h₅ hm hk hg
  choose w hw hr using fun i => (c.valid i).record h₅ hε (c.stationary i)
  obtain ⟨_,_,l,hl⟩ := I.exact_table hr (by rw [c.duration,sub_self,abs_zero]; exact I.positive)
  have ho := ArmRecord.observations (D:=B.circuits l) hl
  have he : B.length l = ArmRecord.phaseLength b w := ho.1
  exact ⟨w,l,hw,hl,he,show B.first l = _ by rw [CircuitFamily.first,he]; rfl,ho.2⟩

end SampledCycle
end Polygon.Transfer.NormalForm.Sectors
