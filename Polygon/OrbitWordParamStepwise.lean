import Polygon.OrbitWordParamShort

/-! # Per-step spectral tests and arbitrary positive time subdivisions -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Tail Hexagon.Packet.Spectral
attribute [local instance] Hexagon.Packet.Spectral.pathFinite

namespace LocalStep
variable {K : Body} {A : LocalStep K} {l : List Step}

lemma modeTotal_le {j : ℕ} {M : ℝ} (hp : ∀ a ∈ l,
    (∑ i, ‖exactStep K a i (basis K j) - A a i (basis K j)‖) ≤ a.dt * M) :
    modeTotal A j l ≤ time l * M := by
  induction l with
  | nil => change (0:ℝ) ≤ 0 * M; rw [zero_mul]
  | cons a l ih =>
    change modeCost A j a + modeTotal A j l ≤ (a.dt + time l) * M
    rw [add_mul]
    exact add_le_add ((mode_cost_le A j a).trans (hp a (List.mem_cons_self ..)))
      (ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)))

lemma amplification_le {D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ a ∈ l, 0 ≤ a.dt ∧ ‖recombine A a‖ ≤ Real.exp (D * a.dt)) :
    amplification A l ≤ Real.exp (D * time l) := by
  induction l with
  | nil => change (1:ℝ) ≤ Real.exp (D*0); rw [mul_zero,Real.exp_zero]
  | cons a l ih =>
    change max 1 ‖recombine A a‖ * amplification A l ≤ Real.exp (D*(a.dt + time l))
    rw [mul_add,Real.exp_add]
    obtain ⟨ht,hu⟩ := hp a (List.mem_cons_self ..)
    exact mul_le_mul (max_le (Real.one_le_exp (mul_nonneg hD ht)) hu)
      (ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)))
      (zero_le_one.trans (amplification_ge A l)) (Real.exp_pos _).le

end LocalStep

variable {n k r d : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {C : Cutoff} {x : space n} {B : CircuitFamily n r k} {hc : Away C}

namespace Schedule
variable {S : Schedule B d} {A : ShortTime hn hR x}

theorem mode_test (h : ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ S.stops h s,
      0 ≤ a.dt ∧ ‖(A h s).recombine a‖ ≤ Real.exp (D * a.dt) ∧
      ∀ j, C.band.weight (h * speed (domain hn hR x h s) j) ≠ 0 →
        (∑ i, ‖LocalStep.exactStep (domain hn hR x h s) a i (basis _ j) -
          A h s a i (basis _ j)‖) ≤ a.dt * (M * h^(target r + 2))) :
    S.AccurateModes (C:=C) A := by
  obtain ⟨M,D,hM,hD,h⟩ := h
  refine ⟨Real.exp (D * B.L) * B.L * M,mul_nonneg (mul_nonneg (Real.exp_pos _).le B.pos.le) hM,?_⟩
  filter_upwards [h] with h he s hs j hj
  have ha := LocalStep.amplification_le (A:=A h s) (l:=S.stops h s) hD (fun a ha =>
    ⟨(he s hs a ha).1,(he s hs a ha).2.1⟩)
  have hm := LocalStep.modeTotal_le (A:=A h s) (l:=S.stops h s) (j:=j)
    (M:=M * h^(target r+2)) (fun a ha => (he s hs a ha).2.2 j hj)
  rw [S.duration] at ha hm
  exact (mul_le_mul ha hm ((A h s).mode_nonneg j _) (Real.exp_pos _).le).trans (le_of_eq (by ring))

theorem substituted_exact (S : Schedule B d) (hn : 3 ≤ n) (hR : Regular n R) (hc : Away C)
    (x : space n) (i : Fin k ⊕ Fin d) :
    S.substituted (hn:=hn) (hR:=hR) (x:=x)
      (fun h s => LocalStep.exactStep (domain hn hR x h s)) hc i = S.block hn hR hc x i := by
  funext h s
  simp only [substituted,block,word,LocalStep.factors_exact]

theorem Models.short {Q : Fin k → LocalDensity → Prop} (H : S.Models hn hR hc x Q) :
    S.ShortModels (hn:=hn) (hR:=hR) (x:=x)
      (fun h s => LocalStep.exactStep (domain hn hR x h s)) hc Q where
  small := Or.inl (S.accurate_exact hn hR x)
  critical i := by simpa only [substituted_exact] using H.critical i
  discarded i := by simpa only [substituted_exact] using H.discarded i

end Schedule

theorem LocalPropagation.short (H : LocalPropagation hn hR hc B) :
    ShortPropagation hn hR hc B := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∀ x, ∃ d, ∃ S : Schedule B d,
      S.Models hn hR hc x (fun i => JetPatched (B.circuits i) C B.L x) at H
    change ∀ x, ∃ d, ∃ (S : Schedule B d) (A : ShortTime hn hR x),
      S.ShortModels A hc (fun i => JetPatched (B.circuits i) C B.L x)
    intro y
    obtain ⟨d,S,hS⟩ := H y
    exact ⟨d,S,_,hS.short⟩

end Polygon.Transfer.NormalForm
