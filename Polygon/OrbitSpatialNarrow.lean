import Polygon.OrbitSpatialWindow
import Polygon.OrbitHexWaveSommerfeldFamily
import Polygon.OrbitSpatialReplace
import Polygon.OrbitWordParamConeSlab

/-! # Positive time slabs on a fine spatial partition -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {C D : Cutoff}
    {A : Layout N} {ρ ε : ℝ} {W : Slab}

variable {n : ℕ} {t : ℝ}

structure Confined (A : Layout N) (ρ t : ℝ) (W : Slab) : Prop where
  short : W.hi < 2*ρ
  captures : W.Captures t
  reaches : ∃ δ : ℝ, W.hi < |t|+δ ∧ ∀ i j,
    ¬ Gap (A.m i) (A.m j) (|t|+δ) → Reach (A.m i) (A.m j) |t|

omit [NeZero N] in
theorem narrow (H : A.Smooth) (ht : 0 < t) (hu : t < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ W : Slab, W.Supported ∧ t-η < W.lo ∧ W.hi < t+η ∧ Confined A ρ t W := by
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j,
      ¬ Gap (A.m i) (A.m j) (|t|+δ) → Reach (A.m i) (A.m j) |t| :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      reach_eventually (H.support i) (H.support j) |t|
  obtain ⟨δ,hδ,hd⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and he).exists
  have hρ := ht.trans hu
  obtain ⟨W,hw,hl,_,hr,hf⟩ := Slab.localize ht (sub_lt_self t hη)
    (show 0 < min η (min ρ δ) by positivity)
  rw [min_def] at hr
  have h₁ : W.hi < t+η ∧ W.hi < t+ρ ∧ W.hi < t+δ := by
    split at hr
    · rename_i ha
      exact ⟨hr,by linarith [(le_min_iff.mp ha).1],by linarith [(le_min_iff.mp ha).2]⟩
    · rename_i ha
      exact ⟨by linarith,by linarith [min_le_left ρ δ],by linarith [min_le_right ρ δ]⟩
  exact ⟨W,hw,hl,h₁.1,by linarith [h₁.2.1],hf.self_of_nhds,δ,by rw [abs_of_pos ht]; exact h₁.2.2,hd⟩

theorem Layout.Valid.family {K : Body} {p : space N} {h : ℝ}
    (H : A.Valid K (displaced p) ρ) (G : Tail.Fan.NormalData K p)
    (L : Confined A ρ t W) (hh : 0 < h) :
    Window.Family K A.m W h t (fun C => A.window p W C h t) :=
  ⟨H.2.1,fun {_} hc => H.window G L.short hc hh t⟩

end Polygon.Transfer.NormalForm.Sectors
