import Polygon.OrbitWordParamConeAnchors
import Polygon.OrbitWordParamConeSites

/-! # Uniform sampling of a moving circuit from ordinary reference cuts -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} [NeZero n] {D : Circuit n (m+1)} {C : Cutoff} {x : space n}

/-- A fixed gate table, with a common radial margin for the original cuts.
The same data serve every time and frequency in a window. -/
structure Plan (D : Circuit n (m+1)) (C : Cutoff) (x : space n) where
  a : ℝ
  b : ℝ
  K : ℝ
  P : Prepared D C a (b+a) K
  drift : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, Near D K h (marked D (h • t • x))
  radial : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
    ∀ s : Arms m, Admits (2*a) b (lengths D 0) s →
      Admits a (b+a) (lengths D (h • t • x)) (shiftCut D (h • t • x) s)

theorem plan (hn : 5 ≤ n) (D : Circuit n (m+1)) (hc : Away C) (x : space n)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ Y : Plan D C x, Y.a = a ∧ Y.b = b := by
  obtain ⟨K,hK,he⟩ := marked_near hn D x
  obtain ⟨P⟩ := prepare D (b:=b+a) hn hc ha hK
  exact ⟨⟨a,b,K,P,he,along_arc x (shiftCut_admits D (by omega) ha b)⟩,rfl,rfl⟩

def Plan.supports (Y : Plan D C x) (s : Arms m) :=
  Admits (2*Y.a) Y.b (lengths D 0) s

theorem plan_at_midpoints (hn : 5 ≤ n) (D : Circuit n (m+1)) (hc : Away C) (x : space n) :
    ∃ Y : Plan D C x, Y.supports (fun i => lengths D 0 i / 2) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (lengths D 0) Finset.univ_nonempty
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (lengths D 0) Finset.univ_nonempty
  have hj' : 0 < lengths D 0 j := D.length_pos j
  obtain ⟨Y,ha,hb⟩ := plan hn D hc x (div_pos hj' (by norm_num : (0:ℝ) < 4)) (lengths D 0 k)
  refine ⟨Y,fun i => ?_⟩
  rw [ha,hb]
  have hl := hj i (mem_univ _)
  have hu := hk i (mem_univ _)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

abbrev Anchored (D : Circuit n (m+1)) (z : space n) (s : Arms m) (p : ℝ) :=
  Chart (lengths D z) (duration D s) (shiftCut D z s) p

theorem Plan.charts (Y : Plan D C x) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s, Y.supports s →
      ∀ p, C.band.weight p ≠ 0 → Nonempty (Anchored D (h • t • x) s p) := by
  filter_upwards [Y.radial] with h hh t ht s hs p hp
  exact chart ((hh t ht s hs).inside Y.P.positive) (C.band.positive_freq p hp)
    (shiftCut_exact D _ s)

structure SitePatch (Y : Plan D C x) (h t p A B : ℝ) (z : ℂ) where
  s : Arms m
  margin : Y.supports s
  frame : Anchored D (h • t • x) s p
  taper : V m → ℂ
  plateau : taper 0 = 1
  derivatives : Jet A B (transport frame.g frame.U
    (fun w => taper w * movingSymbol D Y.P.gates
      (sampled D (h • t • x) (shiftCut D (h • t • x) s))
      (lengths D (h • t • x)) (shiftCut D (h • t • x) s) h p w))
  value : z = C.chi (m+1) p • siteIntegral D (h • t • x) Y.P.gates frame taper h

structure SitePartition (Y : Plan D C x) (h t p A B : ℝ) (z : ℂ) where
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  unity : ∑ i, weight i = 1
  value : Fin count → ℂ
  active : ∀ i, weight i ≠ 0 → Nonempty (SitePatch Y h t p A B (value i))
  split : z = ∑ i, weight i • value i

def SiteWindows (Y : Plan D C x) (L : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ A B : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, Admissible L (F h t) ∧
    ∀ u ∈ Set.Icc 0 L, ∀ p,
      (C.band.weight p = 0 ∧ F h t u p = 0) ∨
      (C.band.weight p ≠ 0 ∧ Nonempty (SitePartition Y h t p A B (F h t u p)))

theorem SiteWindows.moving {Y : Plan D C x} {L : ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℂ}
    (H : SiteWindows Y L F) (hL : totalLength D.legs 0 = L) :
    MovingWindows Y.P L x F := by
  obtain ⟨A,B,hF⟩ := H
  refine ⟨A,B,?_⟩
  filter_upwards [hF,Y.radial,Y.drift] with h hf hr hd t ht
  refine ⟨(hf t ht).1,fun u hu p => ?_⟩
  rcases (hf t ht).2 u hu p with hzero|⟨hp,⟨P⟩⟩
  · exact Or.inl hzero
  refine Or.inr ⟨hp,⟨P.count,P.weight,P.nonneg,P.unity,P.value,?_,P.split⟩⟩
  intro i hi
  obtain ⟨X⟩ := P.active i hi
  have hs := hr t ht X.s X.margin
  have he := hs.inside Y.P.positive
  refine ⟨duration D X.s,(sum_duration D _).trans hL,shiftCut D (h • t • x) X.s,hs,
    X.frame,sampled D (h • t • x) _,?_,X.taper,X.plateau,X.derivatives,?_⟩
  · rw [sampled_zero _ _ he]
    exact hd t ht
  · exact X.value.trans (congrArg (C.chi (m+1) p • ·)
      (siteIntegral_eq _ _ _ X.frame X.taper _ (fun j => (he j).1.trans (he j).2)))


end Cone

end Polygon.Transfer.NormalForm
