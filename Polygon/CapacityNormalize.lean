import Polygon.CapacityContact

/-! Scaling the physical contact graphs by the variational energy. -/
noncomputable section
namespace Polygon.Capacity.Side
open Filter Set
open scoped Topology

variable {f : ℕ → ℝ → ℝ} {E : ℕ → ℝ} {a b : ℝ}

def normalized (f : ℕ → ℝ → ℝ) (E : ℕ → ℝ) (i : ℕ) (x : ℝ) := f i x / E i

theorem Contact.normalize (H : Contact f) (hE : ∀ i, 0 < E i) :
    Contact (normalized f E) where
  interior := by
    intro r hr hre
    filter_upwards [H.interior r hr hre] with i hi
    refine ⟨?_,fun x hx => div_nonneg (hi.2 x hx) (hE i).le⟩
    have he : normalized f E i = (E i)⁻¹ • f i := by
      funext x
      exact div_eq_inv_mul _ _
    rw [he]
    exact hi.1.smul (inv_nonneg.mpr (hE i).le)
  touch := by
    obtain ⟨t,ht,hz⟩ := H.touch
    exact ⟨t,ht,hz.mono fun i hi => by rw [normalized,hi,zero_div]⟩

theorem Contact.compact (H : Contact f) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∀ᶠ i in atTop, ContinuousOn (f i) (Icc a b) ∧ ∀ x ∈ Icc a b, 0 ≤ f i x := by
  obtain ⟨r,hr,hre,ha',hb'⟩ := between ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩
  rw [Real.dist_eq,abs_lt] at ha' hb'
  have hs : Icc a b ⊆ Ioo (edge-r) (edge+r) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  filter_upwards [H.interior r hr hre] with i hi
  have hc := ((hi.1.subset Ioo_subset_Icc_self (convex_Ioo ..)).continuousOn isOpen_Ioo).mono hs
  exact ⟨hc,fun _ hx => hi.2 _ (Ioo_subset_Icc_self (hs hx))⟩

end Polygon.Capacity.Side
