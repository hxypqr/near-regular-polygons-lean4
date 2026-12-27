import Polygon.OrbitWordParamConeRegionRoutes

/-! # Unbounded sector propagation and physical sampling at arbitrary circuit order -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}


namespace Sectors
variable {n k d r : ℕ} [NeZero n] [NeZero r] {R : Body} {C : Cutoff}
    {hn : 3 ≤ n} {hR : Regular n R} {hc : Away C} {x : space n}
    {B : CircuitFamily n (m+1) k} {S : Setup hn hR hc B}

lemma Setup.transfer (S : Setup hn hR hc B) (x : space n) (q : ℝ) :
    Rate q (fun h s => S.trace x h s - S.sectorTrace x h s) := by
  obtain ⟨M,hM⟩ := (S.compare x q).rate
  obtain ⟨N,hN⟩ := (S.sector_estimate x q).rate
  refine ⟨M+N,?_⟩
  filter_upwards [hM,hN] with h hm hn' t ht
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (B.unscaled C hn hR h (t • x)) _).trans ?_
  rw [norm_sub_rev (S.trace x h t)]
  exact add_le_add (hm t ht) (hn' t ht)

lemma Setup.absent (S : Setup hn hR hc B) (x : space n)
    {c : S.Assignment d} {i : Fin k ⊕ Fin d}
    (hi : ∀ p, c p = i → S.forbidden p) :
    Remainder (m+1) hn hR (adjusted B hc) x (S.liveBlock x c i) := by
  classical
  apply Remainder.zero
  refine Eventually.of_forall fun h t _ => Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨hc,hf⟩ := (Finset.mem_filter.mp hp).2
  exact (hf (hi p hc)).elim

/-- Each critical block is compared with the actual cone-jump integral at
the two developments of each sampling site. Separated steps have already
been removed, before any analytic comparison is made. -/
structure RegionModels (S : Setup hn hR hc B) (x : space n) (c : S.Assignment d) : Prop where
  critical : ∀ i, ∃ F, (∃ P : Cone.Plan (B.circuits i) C x, Cone.SiteWindows P B.L F) ∧
    Remainder (m+1) hn hR (adjusted B hc) x
      (fun h s => S.liveBlock x c (.inl i) h s - average B.L (F h s))
  discarded : ∀ j, Remainder (m+1) hn hR (adjusted B hc) x (S.liveBlock x c (.inr j))

theorem RegionModels.assemble {c : S.Assignment d} (H : RegionModels S x c) :
    Nonempty (Local S x) := by
  choose F hF he using H.critical
  choose P hP using hF
  refine ⟨F,P,hP,?_⟩
  let G := fun (i : Fin k) h s => S.liveBlock x c (.inl i) h s - average B.L (F i h s)
  let V := fun j => S.liveBlock x c (.inr j)
  have hg := Rate.sum univ G (fun i _ => (he i).rate)
  have hv := Rate.sum univ V (fun j _ => (H.discarded j).rate)
  obtain ⟨M,hM⟩ := (S.transfer x (target (m+1))).add (hg.add hv)
  refine ⟨M,?_⟩
  filter_upwards [hM,S.live_split x c] with h ha hb s hs
  have he' := ha s hs
  simp only [G,V,hb s hs,sum_sub_distrib] at he'
  refine le_trans (le_of_eq ?_) he'
  congr 1
  abel

/-- Smooth layouts and gate plans exist by `smooth_setup` and
`Cone.plan_at_midpoints` for every strictly diffractive family with n ≥ 5. -/
def RegionWindows (hn : 3 ≤ n) (hR : Regular n R) (hc : Away C)
    {r : ℕ} [NeZero r] (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∃ S : Setup hn hR hc B, ∀ x, ∃ d, ∃ c : S.Assignment d,
      RegionModels S x c

variable {F : CircuitFamily n r k}

theorem RegionWindows.sectors (H : RegionWindows hn hR hc F) : SectorWindows hn hR hc F := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∃ S : Setup hn hR hc F, ∀ x, ∃ d, ∃ c : S.Assignment d, RegionModels S x c at H
    obtain ⟨S,hS⟩ := H
    refine ⟨S,fun x => ?_⟩
    obtain ⟨d,c,hc⟩ := hS x
    exact hc.assemble

theorem RegionWindows.approximation (H : RegionWindows hn hR hc F) :
    F.Approximation C hn hR :=
  H.sectors.approximation

theorem RegionWindows.word (H : RegionWindows hn hR hc F) (j : ℕ) :
    WordProof hn hR j (Wave.moment F.W F.first j) :=
  H.sectors.word j

end Sectors

end Polygon.Transfer.NormalForm
