import Polygon.CornerRateDirections
import Polygon.CornerRateMixed

/-! Tripling the number of evenly spaced supporting directions
produces nested polygons. Their intersection recovers any compact
convex figure, including a segment or a point. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

def meshSize (k : ℕ) : ℕ := 3^(k+1)

lemma mesh_three (k : ℕ) : 3 ≤ meshSize k := by
  unfold meshSize
  rw [pow_succ]
  have h : 0 < (3:ℕ)^k := by positivity
  omega

lemma mesh_normal (k : ℕ) (i : Fin (meshSize k)) :
    ∃ j : Fin (meshSize (k+1)), normal j = normal i := by
  have h : meshSize (k+1) = meshSize k * 3 := by unfold meshSize; rw [pow_succ]
  let j : Fin (meshSize (k+1)) := ⟨i.val*3+1,by rw [h]; omega⟩
  refine ⟨j,?_⟩
  have he : (j.val:ℝ) = (i.val:ℝ)*3+1 := by simp [j]
  have hn : 0 < (meshSize k:ℝ) := by exact_mod_cast (show 0 < meshSize k by
    have := mesh_three k; omega)
  rw [normal,normal,he,turn,turn,h]
  push_cast
  field_simp
  ring

lemma mesh_dense {t} (ht : t ∈ Ico 0 (2*π)) :
    t ∈ closure (⋃ k, range (normal (n:=meshSize k))) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 3 by norm_num)
  have hlim : Tendsto (fun k => (meshSize k:ℝ)) atTop atTop := by
    simpa [meshSize,Function.comp_def] using hpow.comp (tendsto_add_atTop_nat 1)
  obtain ⟨k,hk⟩ := ((tendsto_const_nhds (x:=2*π)).div_atTop hlim).eventually
    (gt_mem_nhds hε) |>.exists
  let n := meshSize k
  let d := turn n
  have hd : 0 < d := (turn_mem (mesh_three k)).1
  have hu : t/d < (n:ℝ) := (div_lt_iff₀ hd).mpr (ht.2.trans_eq (turn_mul (mesh_three k)).symm)
  let i : Fin n := ⟨⌊t/d⌋₊,Nat.floor_lt (div_nonneg ht.1 hd.le) |>.mpr hu⟩
  have hl : (i.val:ℝ)*d ≤ t := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht.1 hd.le))
  have hr : t < ((i.val:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t/d))
  have he : normal i = (i.val:ℝ)*d+d/2 := by
    unfold normal d turn
    ring
  refine ⟨normal i,mem_iUnion.mpr ⟨k,mem_range_self i⟩,?_⟩
  change d < ε at hk
  rw [Real.dist_eq,abs_lt,he]
  constructor <;> linarith

lemma mesh_decreasing (X : Set Plane) : Antitone (fun k => outer (meshSize k) X) := by
  apply antitone_nat_of_succ_le
  intro k x hx i
  obtain ⟨j,hj⟩ := mesh_normal k i
  rw [← hj]
  exact hx j

end Polygon.CornerRate
