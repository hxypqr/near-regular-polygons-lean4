import Polygon.SharpScale
import Polygon.SharpPaths

/-! # Degree obstruction for fixed-time heat data, at every order -/
noncomputable section
namespace Polygon
open Filter Topology
namespace Sharp
variable {n : ℕ} {ι : Type} [Fintype ι] {R : Body}

lemma joint_bound {F : ι → Body → ℝ} {P Q : ℝ → Body}
    (h : ∀ i, ∃ b : ℝ, 0 < b ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), |F i (P s) - F i (Q s)| ≤ b*s^n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), error F (P s) (Q s) ≤ B*s^n := by
  choose b hb hh using h
  have hn : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => (hb i).le
  refine ⟨(∑ i, b i)+1, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr hh, self_mem_nhdsWithin] with s hs hp
  change 0 < s at hp
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((∑ i, b i)+1)*s^n)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (hs i).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f:=b) (fun k _ => (hb k).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity))

theorem obstruction [NeZero n] (hn : 3 ≤ n) (hR : Regular n R)
    (F : ι → Body → ℝ) (hF : ∀ i, Observable hn hR (F i))
    {α ε δ C : ℝ} (hα : 1/(n:ℝ) < α) (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ P Q : Body, NGon n P ∧ NGon n Q ∧ gap P R < ε ∧ gap Q R < ε ∧
      error F P Q < δ ∧ C * (error F P Q)^α < gap P Q := by
  obtain ⟨P,Q,c,hc,hp,hq,hg,h⟩ := paths hn hR
  obtain ⟨B,hB,hb⟩ := joint_bound (F:=F) (P:=P) (Q:=Q) (n:=n) (fun i => h _ (hF i))
  exact violates (by omega) hα hc hB hp hq hg hb hε hδ hC

end Sharp

def heatError {ι : Type} [Fintype ι] (t : ι → ℝ) (P Q : Body) :=
  ‖fun i => heat P (t i) - heat Q (t i)‖

/-- No finite choice of positive observation times gives a local exponent
above 1/n, even if both competitors are nearby n-gons. -/
theorem heat_exponent_obstruction {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R)
    {ι : Type} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    {α ε δ C : ℝ} (hα : 1/(n:ℝ) < α) (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ P Q : Body, NGon n P ∧ NGon n Q ∧ gap P R < ε ∧ gap Q R < ε ∧
      heatError t P Q < δ ∧ C * (heatError t P Q)^α < gap P Q := by
  letI : NeZero n := ⟨by omega⟩
  exact Sharp.obstruction hn hR (fun i P => heat P (t i))
    (fun i => Sharp.heat_observable hn hR (ht i)) hα hε hδ hC

end Polygon
