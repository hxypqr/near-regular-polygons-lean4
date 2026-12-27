import Polygon.OrbitRouteResonance
import Polygon.OrbitRouteStringCycle

/-! # Distinct clock phases of all selected corners

The cyclic return equations are enforced in the actual mesh.
As a result, no two visits can coincide even modulo a step.
The separation holds modulo every ground-field multiple of a step. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis
open Unfolding
open scoped Fin.CommRing
variable {n m k : ℕ} [NeZero n] [NeZero m]

lemma interval_step (f : Fin m → ℝ) {i j : Fin m} (hij : i < j) :
    ∑ l ∈ Finset.Ico i j, (f (l+1) - f l) = f j - f i := by
  have h := Finset.sum_Ico_sub (fun x : ℕ => f (Nat.cast x:Fin m)) (show i.val ≤ j.val from hij.le)
  simp only [Nat.cast_succ, Fin.cast_val_eq_self] at h
  rw [←h]
  refine Finset.sum_bij (fun l _ => l.val) ?_ ?_ ?_ ?_
  · intro l hl
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hl
    exact Finset.mem_Ico.mpr ⟨h₁,h₂⟩
  · intro l _ p _ hl
    exact Fin.ext hl
  · intro x hx
    obtain ⟨hx₀,hx₁⟩ := Finset.mem_Ico.mp hx
    exact ⟨⟨x,hx₁.trans j.isLt⟩, Finset.mem_Ico.mpr ⟨hx₀,hx₁⟩,rfl⟩
  · intro l _
    simp

lemma phases_lt {K : Subfield ℝ} {L : Fin m → ℝ} (h : LinearIndependent K L)
    {t : ℝ} {N : ℕ} (ht : (N:ℝ)*t+t = ∑ i, L i)
    {e : Fin m → ℝ} {c : Fin m → K}
    (he : ∀ i, L i = (c i).val*t - (e (i+1) - e i))
    {i j : Fin m} (hij : i < j) (d : K) :
    e i - e j ≠ d.val * t := by
  intro hh
  apply mesh_aperiodic h ht (Finset.Ico i j)
    ⟨i,Finset.mem_Ico.mpr ⟨le_rfl,hij⟩⟩
    ⟨j,fun hj => (lt_irrefl j) (Finset.mem_Ico.mp hj).2⟩
    (∑ l ∈ Finset.Ico i j, c l + d)
  have hc : (↑(∑ l ∈ Finset.Ico i j, c l) : ℝ) = ∑ l ∈ Finset.Ico i j, (c l).val :=
    map_sum K.subtype c _
  simp only [he,Finset.sum_sub_distrib,←Finset.sum_mul,interval_step e hij,
    Subfield.coe_add,hc,add_mul]
  linarith

lemma phases_ne {K : Subfield ℝ} {L : Fin m → ℝ} (h : LinearIndependent K L)
    {t : ℝ} {N : ℕ} (ht : (N:ℝ)*t+t = ∑ i, L i)
    {e : Fin m → ℝ} {c : Fin m → K}
    (he : ∀ i, L i = (c i).val*t - (e (i+1) - e i))
    {i j : Fin m} (hij : i ≠ j) (d : K) :
    e i - e j ≠ d.val * t := by
  rcases lt_or_gt_of_ne hij with hx|hx
  · exact phases_lt h ht he hx d
  intro hh
  apply phases_lt h ht he hx (-d)
  rw [Subfield.coe_neg,neg_mul,←hh,neg_sub]

namespace SampledCycle

variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {h₅ : 5 ≤ n} {S : Shear.Selection n (canonical h₅).available (Fin m)}
    {O : Fin k → Order n m (Fin m)} (I : IsolatedWindow h₅ hR S O)
    {P : Subdivision hn hR (∑ j, S.length j)} {Y : Mesh P}
    {a : Fin m → Fin n} {s : Fin m → StringPath Y}

include I in
theorem independent (c : SampledCycle a s) (hε : Y.ε ≤ P.radius) :
    LinearIndependent (ground n) (fun i => (s i).time (a i) (a (i+1))) := by
  obtain ⟨_,_,l,hl⟩ := I.arms (a:=a) (c.arcs h₅ hε)
    (by rw [c.duration,sub_self,abs_zero]; exact I.positive)
  have he : (fun i => (s i).time (a i) (a (i+1))) = fun i => ((O l).legs h₅ S i).length 0 :=
    funext fun i => (hl i).2.2.1.symm
  rw [he]
  exact (O l).independent_length h₅ S

include I in
theorem separated (c : SampledCycle a s) (hε : Y.ε ≤ P.radius)
    {i j : Fin m} (hij : i ≠ j) (d : ground n) :
    (s i).entry (a i) - (s j).entry (a j) ≠ d.val * P.t := by
  refine phases_ne (c.independent I hε) (P.duration.trans c.duration.symm)
    (e:=fun i => (s i).entry (a i)) (c:=fun i => ((s i).r : ground n) + 1)
    (fun l => ?_) hij d
  change (s l).entry (a l) + (s l).r * P.t + (s l).leave (a (l+1)) =
    ((s l).r + 1 : ℝ) * P.t - ((s (l+1)).entry (a (l+1)) - (s l).entry (a l))
  linarith [c.corner l]

include I in
theorem entry_injective (c : SampledCycle a s) (hε : Y.ε ≤ P.radius) :
    Function.Injective (fun i => (s i).entry (a i)) := by
  intro i j he
  dsimp only at he
  by_contra hh
  exact c.separated I hε hh 0 (by rw [he,sub_self,Subfield.coe_zero,zero_mul])

end SampledCycle
end Polygon.Transfer.NormalForm.Sectors
