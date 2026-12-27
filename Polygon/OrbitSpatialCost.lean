import Polygon.OrbitSpatialLoopRate
import Polygon.OrbitSpatialMajorant
import Polygon.OrbitSpatialNarrow

/-! # Spatial estimates on the kernels of both frequency cutoffs -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

def Layout.supports (A : Layout N) (i : Fin A.count) := tsupport (A.m i).f

def Layout.mass (A : Layout N) (y : Plane) := ∑ i, ‖(A.m i).f y‖

omit [NeZero N] in
lemma Layout.integrable (H : A.Smooth) : Integrable A.mass :=
  integrable_finsetSum _ fun i _ => ((H.smooth i).continuous.integrable_of_hasCompactSupport
    (H.support i)).norm

omit [NeZero N] in
lemma Layout.nonneg (A : Layout N) (y : Plane) : 0 ≤ A.mass y := by
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [NeZero N] in
lemma Layout.le_mass (A : Layout N) (i : Fin A.count) (y : Plane) :
    ‖(A.m i).f y‖ ≤ A.mass y := by
  exact Finset.single_le_sum (f:=fun j => ‖(A.m j).f y‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

def Layout.kernel (A : Layout N) (K : Body) (p : space N)
    (W : Slab) (C : Cutoff) (h t : ℝ) (i : Fin A.count) :=
  Region.slabKernel K W C h t (Tail.Fan.delta p (A.edge i)) (centerFrame p (A.edge i)) (A.m i)

def Layout.prior (A : Layout N) (w : Fin (n+1) → Fin A.count) :=
  predecessor (A.supports (w (Fin.last n))) A.supports w

theorem Layout.step (A : Layout N) (K : Body) (p : space N) (W : Slab)
    (C D : Cutoff) (h t : ℝ) (w : Fin (n+1) → Fin A.count) (i : Fin (n+1)) :
    ∃ E : Cutoff, (E = C ∨ E = D) ∧
      atStep (A.kernel K p W D h t) (A.kernel K p W C h t) w i =
        A.kernel K p W E h t (w i) := by
  refine Fin.lastCases ⟨C,Or.inl rfl,?_⟩ (fun j => ⟨D,Or.inr rfl,?_⟩) i
  · rw [atStep,Fin.lastCases_last]
  · rw [atStep,Fin.lastCases_castSucc]

def Layout.safe (A : Layout N) (p : space N) (a : ℝ) :=
  ∀ i, Tail.Fan.delta p (A.edge i) ∈ Ioo (0:ℝ) π ∧ a ≤ π-Tail.Fan.delta p (A.edge i)

theorem Layout.cost (A : Layout N) (W : Slab) (hc : Away C) (hd : Away D) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (p : space N), A.safe p a → ∀ h t : ℝ, 0 < h → h ≤ 1 →
      ∀ (w : Fin (n+1) → Fin A.count) i,
      Link A.mass (A.prior w i) (A.supports (w i))
        (atStep (A.kernel K p W D h t) (A.kernel K p W C h t) w i) (M/h^2) := by
  obtain ⟨B,hB,hb⟩ := Region.waveKernel_cost W hc ha
  obtain ⟨E,hE,he⟩ := Region.waveKernel_cost W hd ha
  refine ⟨B+E,by positivity,fun K p H h t hh hu w i => ?_⟩
  obtain ⟨J,hJ,hj⟩ := A.step K p W C D h t w i
  rw [hj]
  apply Region.link (by positivity) (A.le_mass (w i))
  intro x _ y _
  obtain ⟨h₁,h₂⟩ := H (w i)
  rw [add_div]
  rcases hJ with rfl|rfl
  · exact (hb _ h₁ h₂ _ x y h t hh hu).trans (le_add_of_nonneg_right (by positivity))
  exact (he _ h₁ h₂ _ x y h t hh hu).trans (le_add_of_nonneg_left (by positivity))

theorem Layout.safe_near (A : Layout N) {R : Body} (hn : 3 ≤ N) (hR : Regular N R) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in 𝓝 (0 : space N), A.safe p a := by
  let d := Tail.Fan.delta (0 : space N) 0
  have hd : d < π := ((normal_data hn hR).self_of_nhds.gap 0).2
  refine ⟨(π-d)/2,by linarith,?_⟩
  have he (i : Fin N) : ∀ᶠ p in 𝓝 (0 : space N), Tail.Fan.delta p i < (π+d)/2 := by
    refine (delta_continuous hn i).eventually_lt continuousAt_const ?_
    rw [show Tail.Fan.delta (0 : space N) i = d by simp only [d,delta_zero hn]]
    linarith
  filter_upwards [normal_data hn hR,eventually_all.mpr he] with p hg hu i
  exact ⟨hg.gap _,by linarith [hu (A.edge i)]⟩

end Polygon.Transfer.NormalForm.Sectors
