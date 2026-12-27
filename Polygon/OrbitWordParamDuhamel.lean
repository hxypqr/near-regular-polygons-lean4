import Polygon.OrbitWordParamStepwise

/-! # Short-time stability from a local half-wave equation on the active modes -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Spectral

section ODE
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Rotate out the Dirichlet eigenfrequency. A residual estimate on the
right half-wave equation then costs just one factor of the elapsed time. -/
theorem mode_duhamel {u v : ℝ → E} {T w ε : ℝ} (ht : 0 ≤ T)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (v t) (Set.Icc 0 T) t)
    (he : ∀ t ∈ Set.Icc 0 T, ‖v t + ((w:ℂ)*Complex.I) • u t‖ ≤ ε) :
    ‖phase (-T*w) • u 0 - u T‖ ≤ T * ε := by
  let p := fun t : ℝ => phase ((t-T)*w)
  let g := fun t : ℝ => p t • (v t + ((w:ℂ)*Complex.I) • u t)
  have hp (t : ℝ) : HasDerivAt p (p t * ((w:ℂ)*Complex.I)) t := by
    simpa only [p,phase,one_mul] using
      (((((hasDerivAt_id' t).sub_const T).mul_const w).ofReal_comp).mul_const Complex.I).cexp
  have hg (t) (hs : t ∈ Set.Icc 0 T) : HasDerivWithinAt (p • u) (g t) (Set.Icc 0 T) t := by
    rw [show g t = p t • v t + (p t * ((w:ℂ)*Complex.I)) • u t by
      dsimp only [g]
      rw [smul_add,smul_smul]]
    exact (hp t).hasDerivWithinAt.smul (hd t hs)
  have hb (t) (hs : t ∈ Set.Icc 0 T) : ‖g t‖ ≤ ε := by
    dsimp only [g,p]
    rw [norm_smul,norm_phase,one_mul]
    exact he t hs
  have hm := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    (Set.right_mem_Icc.mpr ht) (Set.left_mem_Icc.mpr ht)
  change ‖p 0 • u 0 - p T • u T‖ ≤ ε * ‖0 - T‖ at hm
  rw [show p 0 = phase (-T*w) by simp [p],
    show p T = 1 by simp [p,phase],one_smul,zero_sub,norm_neg,Real.norm_of_nonneg ht,
    mul_comm ε] at hm
  exact hm

end ODE

namespace LocalStep
variable {K : Body} {A : LocalStep K} {a : Step} {l : List Step} {j : ℕ} {ε : ℝ}

/-- Input in the actual mass space. The equation is tested only on the
eigenvectors for which the cutoff is nonzero. -/
def Equation (A : LocalStep K) (j : ℕ) (a : Step) (ε : ℝ) : Prop :=
  ∃ u v : ℝ → Mass K, u 0 = basis K j ∧ u a.dt = recombine A a (basis K j) ∧
    (∀ t ∈ Set.Icc 0 a.dt, HasDerivWithinAt u (v t) (Set.Icc 0 a.dt) t) ∧
    ∀ t ∈ Set.Icc 0 a.dt, ‖v t + (↑(speed K j)*Complex.I) • u t‖ ≤ ε

lemma Equation.cost (H : Equation A j a ε) (ht : 0 ≤ a.dt) :
    modeCost A j a ≤ a.dt * ε := by
  obtain ⟨u,v,h0,h1,hd,he⟩ := H
  have hm := mode_duhamel ht hd he
  rw [h0,h1] at hm
  rw [modeCost,U_basis]
  exact hm

theorem equation_bound (H : ∀ a ∈ l, 0 ≤ a.dt ∧ Equation A j a ε) :
    modeTotal A j l ≤ time l * ε := by
  induction l with
  | nil => change (0:ℝ) ≤ 0 * ε; rw [zero_mul]
  | cons a l ih =>
    change modeCost A j a + modeTotal A j l ≤ (a.dt + time l) * ε
    rw [add_mul]
    obtain ⟨ht,ha⟩ := H a (List.mem_cons_self ..)
    exact add_le_add (ha.cost ht) (ih (fun b hb => H b (List.mem_cons_of_mem _ hb)))

end LocalStep

variable {n k r d : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {C : Cutoff} {x : space n} {B : CircuitFamily n r k}

namespace Schedule
variable {S : Schedule B d} {A : ShortTime hn hR x}

/-- Neither a trace comparison nor a bound on the number of stops is needed. -/
theorem equation_test (H : ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ S.stops h s,
      0 ≤ a.dt ∧ ‖(A h s).recombine a‖ ≤ Real.exp (D * a.dt) ∧
      ∀ j, C.band.weight (h * speed (domain hn hR x h s) j) ≠ 0 →
        (A h s).Equation j a (M * h^(target r + 2))) :
    S.AccurateModes (C:=C) A := by
  obtain ⟨M,D,hM,hD,h⟩ := H
  refine ⟨Real.exp (D * B.L) * B.L * M,mul_nonneg (mul_nonneg (Real.exp_pos _).le B.pos.le) hM,?_⟩
  filter_upwards [h] with h he s hs j hj
  have ha := LocalStep.amplification_le (A:=A h s) (l:=S.stops h s) hD (fun a ha =>
    ⟨(he s hs a ha).1,(he s hs a ha).2.1⟩)
  have hm := LocalStep.equation_bound (A:=A h s) (l:=S.stops h s) (j:=j)
    (ε:=M * h^(target r+2)) (fun a ha => ⟨(he s hs a ha).1,(he s hs a ha).2.2 j hj⟩)
  rw [S.duration] at ha hm
  exact (mul_le_mul ha hm ((A h s).mode_nonneg j _) (Real.exp_pos _).le).trans (le_of_eq (by ring))

end Schedule

end Polygon.Transfer.NormalForm
