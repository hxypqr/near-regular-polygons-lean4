import Polygon.HeatLocate

/-! # Finite localization from heat data in a prescribed short interval

Enumerate its positive rational times, use the sequential continuation
criterion, and retain exactly the distinct times in a sufficient prefix. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology Set

theorem short_locate_of_extend {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hext : ∀ K : ℕ → Body, (∀ t : ℚ, 0 < t → (t : ℝ) < b →
      Tendsto (fun i => heat (K i) (t : ℝ)) atTop (𝓝 (heat R (t : ℝ)))) →
      ∀ m : ℕ, Tendsto (fun i => heat (K i) ((m:ℝ)+1)) atTop (𝓝 (heat R ((m:ℝ)+1)))) :
    ∃ (ε : ℝ) (J : ℕ) (t : Fin J → ℝ), 0 < ε ∧ (∀ i, t i ∈ Set.Ioo 0 b) ∧
      Function.Injective t ∧ ∀ P K : Body, gap P R < ε →
      (∀ i, |heat P (t i) - heat K (t i)| ≤ ε) → gap K R < r := by
  classical
  let I := {t : ℚ // 0 < t ∧ (t:ℝ) < b}
  obtain ⟨q,hq,hqb⟩ := exists_rat_btwn hb
  letI : Nonempty I := ⟨⟨q,by exact_mod_cast hq,hqb⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  let u (j : ℕ) : ℝ := (f j).val
  have hu (j : ℕ) : u j ∈ Ioo 0 b :=
    ⟨by unfold u; exact_mod_cast (f j).property.1,(f j).property.2⟩
  have he (K : ℕ → Body)
      (h : ∀ m : ℕ, Tendsto (fun i => heat (K i) (u m)) atTop (𝓝 (heat R (u m)))) :
      ∀ j, Tendsto (fun i => eigen (K i) j) atTop (𝓝 (eigen R j)) := by
    apply from_moments
    apply hext K
    intro t ht htb
    obtain ⟨j,hj⟩ := hf ⟨t,ht,htb⟩
    simpa only [u,hj] using h j
  obtain ⟨ε,J,hε,h⟩ := locate_of_samples hn hR u (fun j => (hu j).1) he hr
  let s := Set.range (fun i : Fin J => u i)
  letI : Fintype s := (finite_range _).fintype
  let e := (Fintype.equivFin s).symm
  let t := fun i => (e i).val
  refine ⟨ε,_,t,hε,fun i => ?_,Subtype.val_injective.comp e.injective,?_⟩
  · obtain ⟨j,hj⟩ := (e i).property
    rw [show t i = u j from hj.symm]
    exact hu j
  intro P K hp hk
  apply h P K hp
  intro j hj
  obtain ⟨i,hi⟩ := e.surjective ⟨u j,⟨⟨j,hj⟩,rfl⟩⟩
  simpa only [t,hi] using hk i

end Polygon.HeatSample
