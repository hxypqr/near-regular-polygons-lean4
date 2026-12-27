import Polygon.OrbitHexWaveSommerfeldAnnulusSlices
import Polygon.OrbitHexWaveSommerfeldAnnulusWord

/-! Uniform estimates at order-dependent width for a bounded number of
moving intervals on each side of every strict slot. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}

theorem Shielded.schur_many (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (J : ℕ) {W : ℝ} (hw : 0 < W) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
      Tail.Fan.NormalData K z → Y.A.Valid K (displaced z) P.radius → ∀ h ∈ Ioc (0:ℝ) 1,
      let X := Y.restrictedOp Z C D z h S w i
      ‖X‖ ≤ B ∧ Square X (B/h) ∧
        ∀ a : ℝ, 0 < a → ∀ u v : FilterMask,
          Annulus.Slices u (centerFrame z (Y.A.edge (w i))) (W*a) J →
          Annulus.Slices v (centerFrame z (Y.A.edge (w i))) (W*a) J →
          ‖u.multiplier * X * v.multiplier‖ ≤ B*a ∧
            Square (u.multiplier * X * v.multiplier) (B*a^2/h) := by
  obtain ⟨M,B,hM,hB,he⟩ := H.spread hc hd
  refine ⟨_,multiCost_pos hB hM hw J,?_⟩
  filter_upwards [he] with z h₀
  intro K G hv h hh
  obtain ⟨hk,ha⟩ := Y.slot_kernels hv G hz hc hd hh.1 (S.label i,w i)
  exact (h₀ G h hh).group (gate_control (support_mask ..) hk) (gate_acts _ ha) hw J

private lemma many_square_le {X : Operators Ambient} {u v : ℝ} (h : Square X u)
    (hu : u ≤ v) : Square X v :=
  fun ι b => ⟨(h ι b).1,(h ι b).2.trans hu⟩

private lemma many_exponent_eq {h M : ℝ} (hh : 0 < h) (m : ℕ) :
    M * (h ^ angleExponent m)^2 / h = M * h^(2*angleExponent m - 1) := by
  rw [Real.rpow_sub_one hh.ne',←Real.rpow_mul_natCast hh.le]
  norm_num
  rw [mul_comm (angleExponent m),mul_div_assoc]

theorem schur_word_many {A : Finset (Fin (S.degree+1))}
    (H : ∀ i ∈ A, Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (x : space N) (m J : ℕ) {W : ℝ} (hw : 0 < W) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ i ∈ A,
      let X := Y.restrictedOp Z C D (h • t • x) h S w i
      ‖X‖ ≤ B ∧ Square X (B/h) ∧
        ∀ u v : FilterMask,
          Annulus.Slices u (centerFrame (h • t • x) (Y.A.edge (w i))) (W*h^angleExponent m) J →
          Annulus.Slices v (centerFrame (h • t • x) (Y.A.edge (w i))) (W*h^angleExponent m) J →
          ‖u.multiplier * X * v.multiplier‖ ≤ B*h^angleExponent m ∧
            Square (u.multiplier * X * v.multiplier) (B*h^(2*angleExponent m - 1)) := by
  classical
  choose c _ he using fun i : A => (H i.val i.property).schur_many hz hc hd J hw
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
  refine ⟨hn.trans hj,many_square_le hs (div_le_div_of_nonneg_right hj hh.le),?_⟩
  intro u v hu hv
  obtain ⟨h₂,h₃⟩ := hw (h^angleExponent m) (by positivity) u v hu hv
  rw [many_exponent_eq hh m] at h₃
  exact ⟨h₂.trans (mul_le_mul_of_nonneg_right hj (by positivity)),
    many_square_le h₃ (mul_le_mul_of_nonneg_right hj (by positivity))⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh

