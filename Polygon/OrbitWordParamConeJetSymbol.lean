import Polygon.OrbitWordParamConeJetTail

/-! # Arbitrary-order spatial symbol expansion after a smooth change of coordinates -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

open Hexagon.Packet.Front (tail)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} {P : X → Rays}

lemma initial_smooth (W : Slab) {z : Rays} (hl : Legal z.1) (hr : 0 < z.2.1)
    (hs : 0 < z.2.2) : ContDiffAt ℝ ∞ W.initial z := by
  have hp := hl.positive
  have ha : ContDiffAt ℝ ∞ A z.1 := contDiffAt_const.div contDiffAt_fst hp.ne'
  have hb : ContDiffAt ℝ ∞ B z.1 :=
    (contDiffAt_const.mul contDiffAt_snd).div contDiffAt_fst hp.ne'
  have hs₀ : ContDiffAt ℝ ∞ leading z.1 :=
    ha.sin.div ((contDiffAt_const.mul contDiffAt_fst).mul (ha.cos.sub hb.cos))
      (mul_ne_zero (by positivity) (sub_ne_zero.mpr hl.strict))
  have hc := hs₀.comp (f:=Prod.fst) z contDiffAt_fst
  have hh : ContDiffAt ℝ ∞ (fun x : Rays => (√(x.2.1*x.2.2))⁻¹) z :=
    (ContDiffAt.sqrt (by fun_prop) (by dsimp;positivity)).inv (by dsimp;positivity)
  exact (hh.smul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hc)).mul
    (W.window_smooth.contDiffAt.comp z (f:=fun x : Rays => x.2.1+x.2.2) (by fun_prop))

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] [NormedAddCommGroup X] in
lemma symbol_step (A : ℂ) (B : ℕ → X → ℂ) (x : X) (k : ℕ) (q : ℝ) :
    symbol (fun i => Nat.casesOn i A (fun j => B j x)) k q = A + tailSeries B k x q := by
  rw [symbol,Finset.sum_range_succ',tailSeries,add_comm]
  simp only [pow_zero,one_mul]
  rfl

theorem StrictBand.spatial_symbol (H : StrictBand T d U) (W : Slab)
    (hS : IsCompact S) (hp : MapsTo P S U) (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ P x) :
    ∃ (A : ℕ → X → ℂ) (R : ℕ → ℝ → X → ℂ), A 0 = W.initial ∘ P ∧
      (∀ i x, x ∈ S → ContDiffAt ℝ ∞ (A i) x) ∧
      (∀ k, Jet.Uniform S (R k)) ∧
      ∀ k x, x ∈ S → ∀ h p t : ℝ, p/h ≠ 0 →
        W.delay (P x) h p t = phase (p/h*((P x).2.1+(P x).2.2-t)) *
          (symbol (fun i => A i x) k (p/h) + (Complex.I / ((p/h : ℝ):ℂ))^(k+1) * R k (p/h) x) := by

  obtain ⟨F,hF,he,hD⟩ := H.spatial_profile W
  let G := fun x => F (P x)
  have hg (w) (hw : w ∈ S ×ˢ Icc 0 W.hi) :
      ContDiffAt ℝ ∞ (Function.uncurry G) w :=
    (hF (P w.1,w.2) ⟨hp hw.1,hw.2⟩).comp w
      (f:=fun z : X × ℝ => (P z.1,z.2))
      (((hs _ hw.1).comp w contDiffAt_fst).prodMk contDiffAt_snd)
  have hw := W.pos.trans_le W.ordered
  let A : ℕ → X → ℂ := fun i x => Nat.casesOn i (W.initial (P x)) (fun j => Jet.endpoint G j x)
  refine ⟨A,Jet.rest G W.hi,rfl,?_,Jet.uniform_rest hS hw hg,?_⟩
  · intro i x hx
    cases i with
    | zero =>
      obtain ⟨hl,hr,hs'⟩ := H.valid _ (hp hx)
      exact (W.initial_smooth hl hr hs').comp x (hs x hx)
    | succ i => exact Jet.endpoint_smooth hw hg i hx
  intro k x hx h p t hq
  rw [hD _ (hp hx),Jet.expansion hw hg hx (he _ (hp hx)) hq k]
  rw [show symbol (fun i => A i x) k (p/h) = W.initial (P x) +
    tailSeries (Jet.endpoint G) k x (p/h) from symbol_step _ _ _ _ _,add_assoc]

end Polygon.Transfer.NormalForm.Cone.Slab
