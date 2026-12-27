import Polygon.OrbitStagePool

/-! # Preserving all local codes at a single reference point -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Shear.Billiard.Angular
open scoped Fin.CommRing
variable {e : Fin (S.degree+1) → Fin n} {u : Fin (S.degree+1) → Letter}

def retain (P : Subdivision hn hR L) (ℓ : ℝ) : Test P :=
  fun S e X d => ∀ u V, Encoded P ℓ S e u V → dist V X ≤ d → Encoded P ℓ S e u X

def Stable (ℓ : ℝ) (ρ : Accuracy P) :=
  ∀ S e X, Reference P ℓ S e X → ∀ d ∈ Ioc 0 (ρ S e X), retain P ℓ S e X d

theorem retain_small (hℓ : 0 < ℓ) (P : Subdivision hn hR L) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin n) (X : Fin (S.degree+1) → Plane) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), retain P ℓ S e X d := by
  unfold retain
  apply eventually_all.mpr
  intro u
  by_cases h : Encoded P ℓ S e u X
  · exact Eventually.of_forall fun _ _ _ _ => h
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp
    ((encoded_compact hℓ P S e u).isClosed.isOpen_compl.mem_nhds
      (show X ∈ {X | Encoded P ℓ S e u X}ᶜ from h))
  filter_upwards [(eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds]
    with δ hδ Y hy hxy
  exact (hu (mem_ball.mpr (hxy.trans_lt hδ)) hy).elim

theorem choose_stable (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (ht : P.t+P.t < 1/2) :
    ∃ ρ : Accuracy P, (∀ S e X, Reference P ℓ S e X → 0 < ρ S e X) ∧
      Unfold.Extended ℓ ρ ∧ Stable ℓ ρ := by
  let T : Stage.Test P := fun S e X d =>
    (Unfold.uniform P ℓ S e X d ∧ Unfold.supported_tests P S e X d) ∧ retain P ℓ S e X d
  have hT : ∀ S e X, Reference P ℓ S e X → ∀ᶠ d in 𝓝[>] (0:ℝ), T S e X d := by
    intro S e X hx
    exact (((Mobile.varying_rate h₅ ht hℓ hx).and
      ((Unfold.disks_small h₅ hℓ hx).and (Unfold.tests_small P S e X))).and
      (Unfold.supported_small P S e X)).and (retain_small hℓ P S e X)
  obtain ⟨ρ,hρ,hh,_⟩ := Stage.select h₅ hℓ T hT
  exact ⟨ρ,hρ,⟨fun _ _ _ hx _ hd => (hh _ _ _ hx _ hd).1.1,
    fun _ _ _ hx _ hd => (hh _ _ _ hx _ hd).1.2⟩,fun _ _ _ hx _ hd => (hh _ _ _ hx _ hd).2⟩

variable {ρ : Accuracy P} {A : Spot Y Z ℓ η ρ S w}

theorem Stable.preserve (hd : Stable ℓ ρ)
    (h : Encoded P ℓ S (Y.A.edge ∘ w) u X) (hh : ∀ i, X i ∈ Y.A.supports (w i)) :
    Encoded P ℓ S (Y.A.edge ∘ w) u A.center :=
  A.test (T:=retain P ℓ) hd u X h (mem_closedBall.mp (A.centered X hh))

lemma direction {p a b : Plane} (ha : p ≠ a) (hb : p ≠ b)
    (h : dist a b = dist p a + dist p b) : unitDir (p-a) = unitDir (b-p) := by
  apply ext_inner_right ℝ
  intro d
  have hm : IsLocalMin (fun t : ℝ => broken a b (p + t • d)) 0 := by
    filter_upwards with t
    change broken a b (p + (0:ℝ) • d) ≤ broken a b (p + t • d)
    rw [zero_smul,add_zero,broken,broken,←h,dist_comm (p + t • d)]
    exact dist_triangle _ _ _
  have he := ((dist_first ha d).add (dist_first hb d)).deriv.symm.trans hm.deriv_eq_zero
  have hn : unitDir (p-b) = -unitDir (b-p) := by
    rw [unitDir,← neg_sub b p,norm_neg,smul_neg]
    rfl
  rw [hn,inner_neg_left] at he
  linarith

theorem Encoded.asSeed (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (h : Encoded P ℓ S e u X)
    (hn : (directSet e (elapsed P S) X)ᶜ.Nonempty)
    (ho : ∀ i, i ∉ directSet e (elapsed P S) X →
      X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts)
    (hloc : ∀ C : CornerPlan e (elapsed P S) X, C.Located R) :
    Mesh.Seed P S e X (ray ∘ u) := by
  have hcut (i) : i ∈ directSet e (elapsed P S) X ↔ u i ≠ 0 := by
    refine ⟨fun ha hi => ?_,fun hi => (sampled_direct h₅ hℓ h i hi).1⟩
    have hh := h.2.1 i
    rw [Exact,if_pos hi] at hh
    exact (mem_directSet _ _ _ i).mp ha hh
  let l := ray ∘ u
  have hl : l ∈ sheets e (elapsed P S) X := by
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : u i = 0
    · simp [Beam.labels,hcut,l,hi,ray]
    simp only [Beam.labels,hcut,if_pos hi]
    exact (sampled_direct h₅ hℓ h i hi).2
  let C := plan _ _ _ hl
  have h1 (i) : C.before i = source (e i) (u i) (X (previous i)) := by
    simp [C,CornerPlan.before,source,CornerPlan.plan,developments,hcut,l]
  have h2 (i) : C.after i = target (e (i+1)) (u (i+1)) (X (i+1)) := by
    simp [C,CornerPlan.after,target,CornerPlan.plan,developments,hcut,l]

  refine ⟨hl,hloc C,?_,hn,fun i hi => ho i (Finset.mem_compl.mp hi)⟩
  intro i
  apply direction ((hloc C).ne_before i) ((hloc C).ne_after i)
  rw [h1,h2]
  exact h.2.2 i

theorem Stable.seed (hd : Stable ℓ ρ) (hm : 0 < m) (hf : A.Fixed m)
    (h : Encoded P ℓ S (Y.A.edge ∘ w) u X) (hh : ∀ i, X i ∈ Y.A.supports (w i)) :
    Mesh.Seed P S (Y.A.edge ∘ w) A.center (ray ∘ u) := by
  have hc := hd.preserve (A:=A) h hh
  refine hc.asSeed A.high A.pos ?_ hf.2.2.2 A.located
  exact Finset.card_pos.mp (show 0 < A.freeᶜ.card by rwa [hf.2.2.1])

end Stage
end Polygon.Transfer.NormalForm.Sectors
