import Polygon.OrbitBandJunction
import Polygon.OrbitBandSlide

/-! # The residue step for a whole compressed string -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real Filter Topology Module Wave OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {a c : Fin m} {p : Fin m → ℝ} {u : ℝ} {w : Fin k → ℝ}
    {T : Finset (Fin m)} {E : Finset (Fin m × Fin m)}

def row (F : Fin m → Label n A) (D : Fin k → Order n r (Fin m))
    (w : Fin k → ℝ) (E : Finset (Fin m × Fin m)) (d : ℕ) (p : Fin m → ℝ) :=
  moment (masked D (fun j => (F j).chord) w E p) (fun i => (D i).covector F p) d

omit [NeZero n] in
lemma Ports.keep (P : Ports D w a c T) (z : Fin m → Bool)
    (E : Finset (Fin m × Fin m)) (p : Fin m → ℝ) :
    P.junction.retained (masked D z w E p) =
      masked D z (P.junction.retained w) E p := by
  funext i
  simp only [Junction.retained,masked,ite_mul,zero_mul]

theorem Ports.wrap (P : Ports D w a c T) (h₅ : 5 ≤ n) (hr : 4 ≤ r)
    (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c)
    (za : (F a).chord = false) (zc : (F c).chord = false)
    (zb : ∀ i ∈ T, (F i).chord = false)
    (he : Disjoint E (bridge a c T))
    (hu : Mirror.Generic u) (h₁ : Lift n (units n (p a)) u) (h₃ : Lift n (units n (p c)) u)
    (h₂ : ∀ i, w i ≠ 0 → Lift n (units n (p (P.l i))) (u+1) ∧ Lift n (units n (p (P.r' i))) (u+1))
    (hp : Outside F D (E ∪ bridge a c T) p)
    (hw : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
      Outside F D E (sweep n p T c t s) →
        BandProof hn hR d (row F D w E d (sweep n p T c t s))) :
    BandProof hn hR d (row F D (P.junction.retained w) (E ∪ bridge a c T) d p) := by
  let z := fun i => (F i).chord
  let Q := sweep n p T c
  let g := fun t s => masked D z w (E ∪ bridge a c T) (Q t s)
  let ξ := fun t s i => (D i).covector F (Q t s)
  have ht := hp.sweep_first h₅ hr
  have h₀ : Q 0 0 = p := by simp [Q,sweep]
  have eq : P.junction.retained (g 0 0) =
      masked D z (P.junction.retained w) (E ∪ bridge a c T) p := by
    unfold g
    rw [h₀,P.keep]
  have ee : ξ 0 0 = fun i => (D i).covector F p := by unfold ξ; rw [h₀]
  unfold row
  rw [← ee,← eq]
  refine BandProof.wrap P.junction hu (g := g) (ξ := ξ) ?_ ?_ ?_ ?_
    (B := fun t s => BandProof hn hR d (row F D w E d (Q t s))) ?_ ?_
  · filter_upwards [ht] with t h i
    apply continuousAt_const.mul
    apply tendsto_finsetProd
    intro e hh
    have hq := (Finset.mem_sdiff.mp hh).2
    have hq' : e ∉ E ∪ links a T := by
      intro h
      apply hq
      exact Finset.mem_union.mpr ((Finset.mem_union.mp h).imp_right fun h =>
        Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h))))
    exact Test.continuous_slide _ _ (h.2 i e hq') h₅ T
  · intro i
    simp only [g,Q,sweep,slide_zero]
    apply continuousAt_const.mul
    apply tendsto_finsetProd
    intro e hh
    exact Test.continuous _ _ (hp.2 i e (Finset.mem_sdiff.mp hh).2) h₅ c
  · filter_upwards [ht] with t h i x
    exact (D i).slide_covector F h.1 T x
  · intro i x
    simp only [ξ,Q,sweep,slide_zero]
    exact (D i).continuous_covector F hp.1 c x
  · filter_upwards [ht,hw] with t h h'
    filter_upwards [h.sweep_second h₅ ha,h'] with s hs hs'
    exact hs' hs
  · intro t s hs
    have hv (j : Fin m) (hj : j ∈ T) (h : Lift n (units n (p j)) (u+1)) :
        Lift n (units n (Q t s j)) (u+1+s) := by
      have hne : j ≠ c := by rintro rfl; contradiction
      simpa [Q,sweep,slide,shift,hj,hne,units_step] using h.add s
    have hi := P.initial h₅ hr ha hc hac (z := z) za zc zb he (u := u) (t := t) (s := s)
      (p := Q t s) (by simp [Q,sweep,slide,shift,ha,hac,h₁])
      (fun i h => ⟨hv _ (P.left i h).1 (h₂ i h).1,hv _ (P.right i h).1 (h₂ i h).2⟩)
      (by simpa [Q,sweep,slide,shift,hc,units_step] using h₃.add t)
    unfold g
    rw [← hi]
    exact hs

end Polygon.Transfer.Shear.Order
