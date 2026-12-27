import Polygon.OrbitHexWaveSommerfeldAnnulusSlot
import Polygon.OrbitSpatialRestrictedOperators
import Polygon.OrbitWordParamAngular

/-! A single Schur constant for every selected visit and every angular
center along a marked deformation, at the order-dependent angular scale. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}

private lemma square_le {X : Operators Ambient} {u v : ℝ} (h : Square X u)
    (hu : u ≤ v) : Square X v :=
  fun ι b => ⟨(h ι b).1,(h ι b).2.trans hu⟩

private lemma exponent_eq {h M : ℝ} (hh : 0 < h) (m : ℕ) :
    M * (h ^ angleExponent m)^2 / h = M * h^(2*angleExponent m - 1) := by
  rw [Real.rpow_sub_one hh.ne',←Real.rpow_mul_natCast hh.le]
  norm_num
  rw [mul_comm (angleExponent m),mul_div_assoc]

theorem schur_word {A : Finset (Fin (S.degree+1))}
    (H : ∀ i ∈ A, Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (x : space N) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ i ∈ A,
      let X := Y.restrictedOp Z C D (h • t • x) h S w i
      ‖X‖ ≤ B ∧ Square X (B/h) ∧
        ∀ b b' : ℝ, ∀ u v : FilterMask,
          Annulus.Slice u (centerFrame (h • t • x) (Y.A.edge (w i))) (h^angleExponent m) b →
          Annulus.Slice v (centerFrame (h • t • x) (Y.A.edge (w i))) (h^angleExponent m) b' →
          ‖u.multiplier * X * v.multiplier‖ ≤ B*h^angleExponent m ∧
            Square (u.multiplier * X * v.multiplier) (B*h^(2*angleExponent m - 1)) := by
  classical
  choose c _ he using fun i : A => (H i.val i.property).schur hz hc hd
  obtain ⟨M,hM⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 M,le_max_left ..,?_⟩
  filter_upwards [along_arc x (eventually_all.mpr he),along_arc x Y.fine.valid,
    along_arc x (normal_data hn hR),self_mem_nhdsWithin,
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with h he hv hg hh h₁ t ht i hi
  change 0 < h at hh
  let j : A := ⟨i,hi⟩
  have hj : c j ≤ max 1 M := (hM (Set.mem_range_self j)).trans (le_max_right ..)
  obtain ⟨hn,hs,hw⟩ := he t ht j (hg t ht) (hv t ht) h ⟨hh,h₁⟩
  refine ⟨hn.trans hj,square_le hs (div_le_div_of_nonneg_right hj hh.le),?_⟩
  intro b b' u v hu hv
  obtain ⟨h₂,h₃⟩ := hw (h^angleExponent m) (by positivity) b b' u v hu hv
  rw [exponent_eq hh m] at h₃
  exact ⟨h₂.trans (mul_le_mul_of_nonneg_right hj (by positivity)),
    square_le h₃ (mul_le_mul_of_nonneg_right hj (by positivity))⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh

