import Polygon.OrbitHexWindowExactOrbit
import Polygon.OrbitHexWindowExactPartition

/-! # Uniform pointwise coverage of the 48 sampled physical trajectories

The same corner radius works for every basepoint, including all reflection
and vertex times. The cutoff and the spatial weights come from the same
mesh as the propagator expansion. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

namespace HexCurve
variable {p q : Fin 6} {f : ℝ → Plane} {a : ℝ}

lemma Chain.separate (h : Chain R p q L f) (ha : 0 < a) (hb : a < 1) (hc : a ≤ L) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 (L-a),
      InteriorCut 6 r (f t) ∨ InteriorCut 6 r (f (t+a)) := by
  have hm (i j : Fin 6) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 (L-a),
      r < max (dist (f t) (tip i)) (dist (f (t+a)) (tip j)) := by
    let g := fun t => max (dist (f t) (tip i)) (dist (f (t+a)) (tip j))
    have hg : Continuous g := by unfold g; have := h.continuous; fun_prop
    obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (sub_nonneg.mpr hc)) hg.continuousOn
    have hp : 0 < g t := by
      by_contra! hn
      obtain ⟨hi,hj⟩ := max_le_iff.mp hn
      obtain ⟨ht,hu⟩ := ht
      have hh := h.gap t ⟨ht,by linarith⟩ (t+a) ⟨by linarith,by linarith⟩
        (by linarith) i j (dist_eq_zero.mp (le_antisymm hi dist_nonneg))
          (dist_eq_zero.mp (le_antisymm hj dist_nonneg))
      linarith
    filter_upwards [eventually_lt_nhds hp] with r hr t ht using hr.trans_le (hmin ht)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hm i)] with r hr t ht
  by_cases hi : InteriorCut 6 r (f t)
  · exact .inl hi
  unfold InteriorCut at hi
  push Not at hi
  obtain ⟨i,hi⟩ := hi
  exact .inr fun j => (lt_max_iff.mp (hr i j t ht)).resolve_left (not_lt.mpr hi)

def sample (P : Subdivision hn hR L) (f : ℝ → Plane) (t : ℝ) (i : Fin (P.n+1)) :=
  glue f f L (t + (i.val:ℝ)*P.t)

lemma sample_time (P : Subdivision hn hR L) {t : ℝ} (ht : t ∈ Icc 0 L)
    (i : Fin (P.n+1)) : t+(i.val:ℝ)*P.t ∈ Icc 0 (L+L-P.t) := by
  have h := mul_le_mul_of_nonneg_right
    (show (i.val:ℝ) ≤ P.n by exact_mod_cast Nat.le_of_lt_succ i.isLt) P.pos.le
  refine ⟨add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg _) P.pos.le),?_⟩
  linarith [P.duration,ht.2]

theorem sampled (P : Subdivision hn hR L) (h : Chain R p p L f) (hP : P.t < 1) :
    Continuous (sample P f) ∧
    (∀ t ∈ Icc 0 L, ∀ i, sample P f t i ∈ R.pts) ∧
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 L, Clear 6 r (sample P f t) := by
  have hh := h.join h
  refine ⟨continuous_pi fun i => hh.continuous.comp
    (continuous_id.add (continuous_const (y:=(i.val:ℝ)*P.t))),?_,?_⟩
  · intro t ht i
    have hu := sample_time P ht i
    exact hh.inBody _ ⟨hu.1,hu.2.trans (sub_le_self _ P.pos.le)⟩
  have hs : P.t ≤ L := by
    linarith [P.duration,mul_nonneg (Nat.cast_nonneg P.n : (0:ℝ) ≤ P.n) P.pos.le]
  filter_upwards [hh.separate P.pos hP (by linarith [h.pos])] with r hr t ht i
  cases i using Fin.cases with
  | zero =>
    have ha := hr _ (sample_time P ht (Fin.last P.n))
    have he : glue f f L (t + ((Fin.last P.n).val:ℝ)*P.t + P.t) =
        glue f f L (t + ((0 : Fin (P.n+1)).val:ℝ)*P.t) := by
      simp only [Fin.val_last,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero,add_assoc,P.duration]
      rw [glue_right (h.finish.trans h.start.symm) (by linarith [ht.1] : L ≤ t+L),
        add_sub_cancel_right,glue,if_pos ht.2]
    rw [he] at ha
    simpa only [previous,Fin.cases_zero,sample] using ha
  | succ i =>
    have ha := hr _ (sample_time P ht i.castSucc)
    simpa only [sample,previous,Fin.cases_succ,Fin.val_castSucc,Fin.val_succ,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using ha

end HexCurve

theorem hex_pointwise_masks {j : Fin 12} (P : Subdivision hn hR (baseLength (trials j)))
    (hP : P.t < 1) :
    let L := baseLength (trials j)
    let M := Hexagon.Physical.family (trials_pos j)
    ∃ F : Fin 48 → ℝ → Plane, (∀ k, HexCurve.Follows R (M.circuits k) L (F k)) ∧
      ∀ᶠ r in 𝓝 (0:ℝ), ∀ Y : Mesh P, 4 * Y.ε ≤ r →
        ∃ b : CornerCutoff 6 r, (∀ x ∈ R.pts, Y.exteriorField r x = ↑(b.far x)) ∧
        ∀ k, let X := HexCurve.sample P (F k)
          Continuous X ∧ (∀ t ∈ Icc 0 L, Clear 6 r (X t)) ∧
          (∀ E, ∀ t ∈ Icc 0 L, Y.labelMass r E (X t) = b.exterior E (X t)) ∧
          (∀ t ∈ Icc 0 L, ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset,
            (-1:ℝ)^(S \ E).card * Y.labelMass r E (X t) = 1) ∧
          ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
            (∫ t in Icc 0 L, Y.labelMass r E (X t)) = L := by
  obtain ⟨F,hF⟩ := HexCurve.family_curves hR j
  refine ⟨F,hF,?_⟩
  have h k := HexCurve.sampled P (hF k).chain hP
  filter_upwards [eventually_all.mpr fun k => (h k).2.2] with r hr Y hε
  obtain ⟨b,hb,he⟩ := Y.masks_cover hε
  refine ⟨b,hb,fun k => ⟨(h k).1,hr k,fun E t ht => he _ _ ((h k).2.1 t ht),
    fun t ht => Y.labelMass_signed hε ((h k).2.1 t ht) (hr k t ht),?_⟩⟩
  refine b.signed_mass (hF k).chain.pos (h k).1.continuousOn
    (ae_restrict_mem measurableSet_Icc |>.mono (hr k)) _ ?_
  intro E _
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
    he E _ ((h k).2.1 t ht))

end Polygon.Transfer.NormalForm.Sectors

