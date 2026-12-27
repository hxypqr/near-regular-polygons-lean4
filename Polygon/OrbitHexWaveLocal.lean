import Polygon.OrbitHexWaveRoutes
import Polygon.OrbitHexWavePacket

/-! Assembly of the localized trace estimates. Only an estimate on each
strict patch before summing the lifted densities is required. The extra
strict passages and the discarded patches are kept separate. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Finset MeasureTheory OrbitMark Physical Transfer

def Rate (q : ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ A : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ‖f h s‖ ≤ A*h^q

namespace Rate
variable {q r : ℝ} {f g : ℝ → ℝ → ℂ}

lemma lower (hf : Rate q f) (hr : r ≤ q) : Rate r f := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨|A|,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h ha hh hu s hs
  change 0 < h at hh
  exact (ha s hs).trans (mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_ge hh hu.le hr)
    (by positivity) (abs_nonneg _))

lemma add (hf : Rate q f) (hg : Rate q g) : Rate q (fun h s => f h s + g h s) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with h ha hb s hs
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha s hs) (hb s hs))

lemma sum {ι : Type} (S : Finset ι) (F : ι → ℝ → ℝ → ℂ)
    (hF : ∀ i ∈ S, Rate q (F i)) : Rate q (fun h s => ∑ i ∈ S, F i h s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,Eventually.of_forall fun _ _ _ => by simp⟩
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hF i (mem_insert_self _ _)).add (ih (fun k hk => hF k (mem_insert_of_mem hk)))

end Rate

variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C : Cutoff} {j : Fin 12} {x : space 6}

/-- The contribution with the uncancelled normal determinant and
angle-dependent densities from all eight choices of sheet. -/
def normal (C : Cutoff) (L : ℝ) (D : Circuit 6 3) (u : Fin 3 → ℝ) (h : ℝ) (y : space 6) :=
  (h ^ ((1:ℝ)/2)) • (prefactor L *
    ∫ ρ, (C.chi 3 ρ * ∑ η, D.principal u η ρ) •
      phase (ρ*((totalLength D.legs (h • y)-L)/h)))

def main (C : Cutoff) (L : ℝ) (D : Circuit 6 3) (h : ℝ) (y : space 6) :=
  (h ^ ((1:ℝ)/2)) • (prefactor L *
    (D.W • profile C ((totalLength D.legs (h • y)-L)/h)))

lemma normal_eq (L : ℝ) (D : Circuit 6 3) {u : Fin 3 → ℝ} (hu : D.Cuts u) :
    normal C L D u = main C L D := by
  funext h y
  unfold normal main profile
  rw [← integral_smul]
  simp only [D.principal_eq hu C,mul_smul]

lemma Routes.principal (U : Routes j) (h : ℝ) (y : space 6) :
    (∑ D ∈ U.pool, main C (baseLength (trials j)) D h y) =
      principalTrace (trials_pos j) C h y := by
  rw [U.sum_eq,principalTrace,orientations,mul_sum,Finset.smul_sum]
  rfl

/-- Localized analytic inputs with the raw trace and a finite family
of actual critical words. The three exponents are unnormalised. -/
structure Local (hn : 3 ≤ 6) (hR : Regular 6 R) (U : Routes j) (C : Cutoff) (x : space 6) where
  critical : Circuit 6 3 → ℝ → ℝ → ℂ
  extra : ℝ → ℝ → ℂ
  excluded : ℝ → ℝ → ℂ
  split : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    raw hn hR C (baseLength (trials j)) h (s • x) =
      (∑ D ∈ U.pool, critical D h s) + extra h s + excluded h s
  more : Rate (3/4) extra
  off : Rate 1 excluded
  strict : ∀ D ∈ U.pool, ∃ u : Fin 3 → ℝ, D.Cuts u ∧ Rate (3/2) (fun h s =>
    critical D h s - normal C (baseLength (trials j)) D u h (s • x))

theorem Local.remainder {U : Routes j} (T : Local hn hR U C x) :
    Remainder hn hR (trials_pos j) C x := by
  let F := fun (D : Circuit 6 3) (h s : ℝ) => T.critical D h s -
    main C (baseLength (trials j)) D h (s • x)
  have hs (D : Circuit 6 3) (hD : D ∈ U.pool) : Rate (3/4) (F D) := by
    obtain ⟨u,hu,h⟩ := T.strict D hD
    rw [normal_eq _ _ hu] at h
    exact h.lower (by norm_num)
  obtain ⟨A,hA⟩ := ((Rate.sum U.pool F hs).add T.more).add (T.off.lower (by norm_num))
  refine ⟨A,?_⟩
  filter_upwards [hA,T.split] with h ha he s hs'
  have hz := ha s hs'
  simp only [F,sum_sub_distrib,U.principal] at hz
  rw [he s hs',add_sub_right_comm,add_sub_right_comm _ (T.extra h s)]
  exact hz

def Inputs (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ (C : Cutoff) (U : Routes j),
    (∀ x, Nonempty (Local hn hR U C x)) ∧
    ∀ x, Loss6 (fun h => raw hn hR C (baseLength (trials j)) h ∘ Wave.line x)

theorem Inputs.estimates (H : Inputs hn hR) : Estimates hn hR := by
  intro j
  obtain ⟨C,U,h,h'⟩ := H j
  exact ⟨C,fun x => (h x).some.remainder,h'⟩

theorem Inputs.bounds (H : Inputs hn hR) : Physical.Bounds hn hR := H.estimates.bounds

end Polygon.Hexagon.Packet
