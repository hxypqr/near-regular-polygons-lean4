import Polygon.OrbitWordParamConePhase

/-! # From genuine cone responses to the central estimate required by JetPatch -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} [NeZero n] {D : Circuit n (m+1)} {C : Cutoff} {a b K : ℝ}

/-- Preparation is independent of the cut locations and the perturbation. -/
structure Setup (D : Circuit n (m+1)) (C : Cutoff) (a b : ℝ) where
  gates : Gates m
  ε : ℝ
  M : ℝ
  lower : ∀ p, C.band.weight p ≠ 0 → ε ≤ p
  control : CenterControl D a b ε gates M

theorem setup (D : Circuit n (m+1)) (hn : 5 ≤ n) (hc : Away C) (ha : 0 < a) (hb : 0 < b) :
    Nonempty (Setup D C a b) := by
  obtain ⟨ε,hε,hl⟩ := hc
  obtain ⟨G,M,he⟩ := center_control D hn ha hb hε
  exact ⟨G,ε,M,hl,he⟩

def Setup.cost (P : Setup D C a b) (K : ℝ) :=
  K * (P.M + ‖(angular D:ℂ)‖) + P.M

variable {L h p A B : ℝ} {y : space n} {z : ℂ}

theorem Setup.center (P : Setup D C a b) {l s : Arms m}
    (hs : Admits a b l s) (hh : 0 < h) (hu : h ≤ 1)
    (hp : C.band.weight p ≠ 0) {w : ℂ} (hw : ‖w - 1‖ ≤ K * √h) :
    ‖radial l s • (w * symbol D P.gates l s h p 0) - ↑(angular D)‖ ≤ P.cost K * √h := by
  let u := radial l s • symbol D P.gates l s h p 0
  have hM := P.control.1
  have h₀ : ‖u - ↑(angular D)‖ ≤ P.M*h := P.control.2 l s hs h p hh hu (P.lower p hp)
  have h₁ : ‖u‖ ≤ P.M + ‖(angular D:ℂ)‖ :=
    (norm_le_norm_sub_add u (↑(angular D):ℂ)).trans
      (add_le_add (h₀.trans (mul_le_of_le_one_right hM hu)) le_rfl)
  have h₂ : h ≤ √h := by
    rw [Real.le_sqrt hh.le hh.le,pow_two]
    exact mul_le_of_le_one_right hh.le hu
  rw [←mul_smul_comm]
  change ‖w * u - ↑(angular D)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ u _).trans ?_
  rw [← sub_one_mul,norm_mul]
  exact (add_le_add (mul_le_mul hw h₁ (norm_nonneg _) ((norm_nonneg _).trans hw))
    (h₀.trans (mul_le_mul_of_nonneg_left h₂ hM))).trans (le_of_eq (by unfold cost; ring))

/-- A spatial patch using the unscaled product of weak front responses.
The additional spatial cutoff can be a plateau or have a controlled
central perturbation. The leading angular coefficient is derived. -/
structure PhysicalPatch (P : Setup D C a b) (L h p : ℝ) (y : space n)
    (K A B : ℝ) (z : ℂ) where
  T : Arms m
  elapsed : ∑ i, T i = L
  s : Arms m
  radii : Admits a b (lengths D (h • y)) s
  chart : Chart (lengths D (h • y)) T s p
  taper : V m → ℂ
  anchored : ‖taper 0 - 1‖ ≤ K * √h
  derivatives : Jet A B (transport chart.g chart.U
    (fun x => taper x * symbol D P.gates (lengths D (h • y)) s h p x))
  value : z = C.chi (m+1) p • physical D P.gates chart taper h

variable {P : Setup D C a b}

def PhysicalPatch.jet (X : PhysicalPatch P L h p y K A B z)
    (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1) (hp : C.band.weight p ≠ 0) :
    JetPatch D C L h p y (P.cost K) A B z where
  T := X.T
  elapsed := X.elapsed
  s := X.s
  inside := X.radii.inside ha
  chart := X.chart
  a := fun x => X.taper x * symbol D P.gates (lengths D (h • y)) X.s h p x
  derivatives := X.derivatives
  origin := P.center X.radii hh hu hp X.anchored
  integral := X.value.trans (congrArg (C.chi (m+1) p • ·) (physical_eq D P.gates X.chart X.taper h))

structure PhysicalPartition (P : Setup D C a b) (L h p : ℝ) (y : space n)
    (K A B : ℝ) (z : ℂ) where
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  unity : ∑ i, weight i = 1
  value : Fin count → ℂ
  active : ∀ i, weight i ≠ 0 → Nonempty (PhysicalPatch P L h p y K A B (value i))
  split : z = ∑ i, weight i • value i

def PhysicalPartition.jet (X : PhysicalPartition P L h p y K A B z)
    (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1) (hp : C.band.weight p ≠ 0) :
    JetPartition D C L h p y (P.cost K) A B z :=
  ⟨X.count,X.weight,X.nonneg,X.unity,X.value,
    fun i hi => (X.active i hi).map (fun Y => Y.jet ha hh hu hp),X.split⟩

def Windows (P : Setup D C a b) (L : ℝ) (x : space n)
    (F : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ K A B : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, Admissible L (F h t) ∧
    ∀ u ∈ Set.Icc 0 L, ∀ p,
      (C.band.weight p = 0 ∧ F h t u p = 0) ∨
      (C.band.weight p ≠ 0 ∧
        Nonempty (PhysicalPartition P L h p (t • x) K A B (F h t u p)))

variable {x : space n} {F : ℝ → ℝ → ℝ → ℝ → ℂ}

theorem Windows.jet (H : Windows P L x F) (ha : 0 < a) : JetPatched D C L x F := by
  obtain ⟨K,A,B,hF⟩ := H
  refine ⟨P.cost K,A,B,?_⟩
  filter_upwards [hF,self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono
    nhdsWithin_le_nhds] with h hf hh hu t ht
  refine ⟨(hf t ht).1,fun u hu' p => ?_⟩
  exact ((hf t ht).2 u hu' p).imp_right
    (fun hp => ⟨hp.1,hp.2.map (fun X => X.jet ha hh hu.le hp.1)⟩)

theorem Windows.patched (H : Windows P L x F) (ha : 0 < a) : Patched D C L x F :=
  (H.jet ha).patched

end Cone

end Polygon.Transfer.NormalForm
