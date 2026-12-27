import Polygon.OrbitWordParamConeGatesControl
import Polygon.OrbitWordParamConePrescribed
import Polygon.OrbitWordParamConeMotionGate

/-! # One common choice for the stationary expansion and the physical wave model -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors Tail.Fan
variable {n m : ℕ} [NeZero n] {D : Circuit n (m+1)} {R : Body}
variable {C : Cutoff} {x : space n} {s : Arms m}

def Plan.Matched (Y : Plan D C x) : Prop := GatesControl D Y.P.gates Y.a (Y.b + Y.a)

theorem matched_plan (D : Circuit n (m+1)) (hn : 5 ≤ n) (hc : Away C) (x : space n)
    (ha : 0 < a) (b : ℝ) :
    ∃ Y : Plan D C x, Y.a = a ∧ Y.b = b ∧ Y.Matched := by
  obtain ⟨K,hK,he⟩ := marked_near hn D x
  obtain ⟨G,hG⟩ := gates_control D (b:=b+a) hn ha
  obtain ⟨P,hP⟩ := hG.prepare D hn ha hK hc
  refine ⟨⟨a,b,K,P,he,along_arc x (shiftCut_admits D (by omega) ha b)⟩,rfl,rfl,?_⟩
  change GatesControl D P.gates a (b+a)
  rwa [hP]

theorem matched_midpoints (D : Circuit n (m+1)) (hn : 5 ≤ n) (hc : Away C) (x : space n) :
    ∃ Y : Plan D C x, Y.Matched ∧ Y.supports (fun i => lengths D 0 i / 2) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (lengths D 0) Finset.univ_nonempty
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (lengths D 0) Finset.univ_nonempty
  have hj' : 0 < lengths D 0 j := D.length_pos j
  obtain ⟨Y,ha,hb,hY⟩ := matched_plan D hn hc x
    (div_pos hj' (by norm_num : (0:ℝ) < 4)) (lengths D 0 k)
  refine ⟨Y,hY,fun i => ?_⟩
  rw [ha,hb]
  have hl := hj i (Finset.mem_univ _)
  have hu := hk i (Finset.mem_univ _)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

variable {Y : Plan D C x}

theorem Plan.Matched.windows (H : Y.Matched) (hn : 5 ≤ n)
    (hR : Regular n R) (hd : inward D) (hs : Y.supports s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W : Fin (m+1) → Slab.Local, (fun i => (W i).g) = Y.P.gates ∧
      (∀ i, duration D s i - ρ < (W i).W.lo ∧ (W i).W.hi < duration D s i + ρ) ∧
      ∀ᶠ w in 𝓝 ((0,s) : Vars n m), Slab.Valid D W w.1.1 (atSite D w) := by
  have h₃ : 3 ≤ n := by omega
  have ha := Y.P.positive
  have hm {d : ℝ} (h : d ∈ Icc (2*Y.a) Y.b) : d ∈ Ioo Y.a (Y.b + Y.a) :=
    ⟨by linarith [h.1],by linarith [h.2]⟩
  have hcut : D.Cuts s := (show Admits _ _ _ _ from hs).inside (mul_pos two_pos ha)
  choose W hG hl hh hu using fun i : Fin (m+1) => Slab.use_pair (H i)
    (fun e => (legal_angles D hn i e).flip e) ha
    (hm (hs (i-1)).2) (hm (hs i).1) hρ
  refine ⟨W,funext hG,fun i => ⟨hl i,hh i⟩,?_⟩
  have hv : ∀ᶠ w in 𝓝 ((0,s) : Vars n m), ∀ i e,
      Slab.coordinates D w.1.1 (atSite D w) i e ∈ (W i).U e := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun e =>
      Slab.coordinates_cont D hn hcut i e (hu i e)
  have hz : Tendsto (fun w : Vars n m => w.1.1) (𝓝 (0,s)) (𝓝 0) := by
    exact (show Continuous (fun w : Vars n m => w.1.1) by fun_prop).tendsto (0,s)
  filter_upwards [near_sites D h₃ hd hcut,hv,hz.eventually (normal_data h₃ hR)] with w hi hu h i
  refine ⟨h.gap _,(in_sector h _ _).mp (hi i).1,(in_sector h _ _).mp (hi i).2,fun e => ?_⟩
  rw [Slab.coordinates_eq D h hi]
  exact hu i e


end Polygon.Transfer.NormalForm.Cone
