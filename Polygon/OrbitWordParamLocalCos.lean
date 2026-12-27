import Polygon.OrbitWordParamShort
import Polygon.OrbitHexWaveCosineRoll

/-! # Uniform finite-window cosine replacement in arbitrary circuit order -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}


open Tail Hexagon.Packet.Spectral

namespace LocalStep

variable {K : Body} {D C : Cutoff}
local notation "flow" => Hexagon.Packet.Spectral.U

/-- Bounded-time cosine inversion after applying one spatial filter. -/
def truncated (K : Body) (hc : Away D) (δ h : ℝ) : LocalStep K :=
  fun a i => localCos K hc a.dt h δ * (a.cuts.mask i).op K

lemma recombine_truncated (hc : Away D) (δ h : ℝ) (a : Step) :
    (truncated K hc δ h).recombine a = localCos K hc a.dt h δ := by
  simp only [truncated,recombine,← Finset.mul_sum,a.cuts.sum,mul_one]

theorem truncated_bound (H : Surrounds D C) (a : Step) {δ h ε : ℝ}
    (he : ‖flow K a.dt * band K D h - localCos K H.away a.dt h δ‖ ≤ ε) :
    ‖(truncated K H.away δ h).recombine a‖ ≤ Real.exp ε := by
  rw [recombine_truncated]
  refine (norm_le_norm_sub_add _ (flow K a.dt * band K D h)).trans ?_
  rw [norm_sub_rev]
  refine (add_le_add he ((norm_mul_le (flow K a.dt) (band K D h)).trans ?_)).trans (Real.add_one_le_exp ε)
  exact mul_le_one₀ (U_bound K a.dt) (norm_nonneg (band K D h)) (H.contracts K h)

theorem truncated_mode (H : Surrounds D C) (a : Step) {δ h ε : ℝ}
    (he : ‖flow K a.dt * band K D h - localCos K H.away a.dt h δ‖ ≤ ε)
    (j : ℕ) (hj : C.band.weight (h * speed K j) ≠ 0) :
    (truncated K H.away δ h).modeCost j a ≤ ε := by
  have hp : band K D h (basis K j) = basis K j := by
    rw [band_basis,bandCoeff,H.plateau _ hj,Complex.ofReal_one,one_smul]
  rw [modeCost,recombine_truncated]
  have hh := (flow K a.dt * band K D h - localCos K H.away a.dt h δ).le_opNorm (basis K j)
  rw [(basis K).orthonormal.norm_eq_one,mul_one,_root_.sub_apply] at hh
  change ‖flow K a.dt (band K D h (basis K j)) - _‖ ≤ _ at hh
  rw [hp] at hh
  exact hh.trans he

theorem finite_bound (A : LocalStep K) (j : ℕ) (l : List Step) {ε : ℝ}
    (hp : 0 ≤ ε) (hb : ∀ a ∈ l, ‖A.recombine a‖ ≤ Real.exp ε) (he : ∀ a ∈ l, A.modeCost j a ≤ ε) :
    A.amplification l ≤ Real.exp ((l.length:ℝ) * ε) ∧ A.modeTotal j l ≤ (l.length:ℝ) * ε := by
  induction l with
  | nil => simp [amplification,modeTotal]
  | cons a l ih =>
    obtain ⟨ha,hm⟩ := ih (fun b h => hb b (List.mem_cons_of_mem _ h))
      (fun b h => he b (List.mem_cons_of_mem _ h))
    have h₂ : max 1 ‖A.recombine a‖ ≤ Real.exp ε := max_le (Real.one_le_exp hp) (hb a (List.mem_cons_self ..))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ ε,Real.exp_add]
    exact ⟨mul_le_mul h₂ ha (zero_le_one.trans (A.amplification_ge l)) (Real.exp_pos _).le,
      add_le_add (he a (List.mem_cons_self ..)) hm⟩

end LocalStep

variable {n k r d : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {C D : Cutoff} {x : space n} {B : CircuitFamily n r k}

def shortCos (hn : 3 ≤ n) (hR : Regular n R) (x : space n) (hd : Away D)
    (δ : ℝ) : ShortTime hn hR x :=
  fun h s => LocalStep.truncated (domain hn hR x h s) hd δ h

namespace Schedule
variable {S : Schedule B d}

/-- Allows polynomially many steps, with no lower bound on their lengths. -/
def PolynomialStops (S : Schedule B d) : Prop :=
  ∃ (p : ℕ) (N : ℝ), 0 ≤ N ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ((S.stops h s).length:ℝ) * h^p ≤ N

theorem bounded_stops {N : ℕ}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, (S.stops t s).length ≤ N) :
    S.PolynomialStops := by
  refine ⟨0,N,by positivity,?_⟩
  filter_upwards [h] with t ht s hs
  rw [pow_zero,mul_one]
  exact_mod_cast ht s hs

theorem truncation (H : Surrounds D C) {δ : ℝ} (hd : 0 < δ) (hp : S.PolynomialStops) :
    S.AccurateModes (C:=C) (shortCos hn hR x H.away δ) := by
  obtain ⟨p,N,hN,hp⟩ := hp
  obtain ⟨M,hM,he⟩ := rapid_local H.away hd (p + (r+2))
  refine ⟨Real.exp (M*N) * (M*N),by positivity,?_⟩
  filter_upwards [hp,self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with h hL hh hu s hs j hj
  change 0 < h at hh
  let K := domain hn hR x h s
  let ε := M * h^(p+(r+2))
  let A := LocalStep.truncated K H.away δ h
  have hε : 0 ≤ ε := by unfold ε; positivity
  obtain ⟨ha,hm⟩ := LocalStep.finite_bound A j (S.stops h s) hε
    (fun a _ => LocalStep.truncated_bound H a (he K a.dt h hh))
    (fun a _ => LocalStep.truncated_mode H a (he K a.dt h hh) j hj)
  have hq : h ^ (r+2) ≤ h ^ (target r + 2) := by
    rw [← Real.rpow_natCast h (r+2)]
    apply Real.rpow_le_rpow_of_exponent_ge hh hu.le
    unfold target
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  have he' : ((S.stops h s).length:ℝ) * ε ≤ M*N * h^(target r+2) := by
    calc
      _ = M * (((S.stops h s).length:ℝ) * h^p) * h^(r+2) := by
        unfold ε
        rw [pow_add]
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hL s hs) hM) hq (by positivity) (by positivity)
  have hs' : h ^ (target r+2) ≤ 1 := Real.rpow_le_one hh.le hu.le
    (by unfold target; linarith [Nat.cast_nonneg (α:=ℝ) r])
  have ha' := ha.trans (Real.exp_le_exp.mpr
    (he'.trans (mul_le_of_le_one_right (mul_nonneg hM hN) hs')))
  rw [mul_assoc (Real.exp _)]
  exact mul_le_mul ha' (hm.trans he') (A.mode_nonneg j _) (Real.exp_pos _).le

end Schedule


end Polygon.Transfer.NormalForm
