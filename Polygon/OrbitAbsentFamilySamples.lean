import Polygon.OrbitAbsentFamilyOrbit
/-! # Interior passages on general sampled physical circuits

Each leg follows its actual reflection word. The only times when a sample
meets the boundary form a finite set. Thus a block without an interior
passage has zero coefficient for any admissible mobile refinement. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical Fin.CommRing
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body} {σ L : ℝ} {hn : 3 ≤ n} {hR : Regular n R}
namespace FamilyCurve
open Shear Shear.Billiard Ray
open HexCurve (faults faults_line faults_glue)

variable {a b : ℝ} {f g : ℝ → Plane} {p q v : Plane} {w : List (Fin n)}

lemma Recorded.finite (h : Recorded R q w p v a f) : (faults R a f).Finite := by
  induction w generalizing p v a f with
  | nil =>
    obtain ⟨h,_,rfl⟩ := h
    exact faults_line h
  | cons i w ih =>
    obtain ⟨s,g,h,_,hg,rfl⟩ := h
    simpa only [show s+(a-s)=a by ring] using faults_glue (faults_line h) (ih hg)

lemma Along.finite {D : Leg n} (h : Along R D f) : (faults R (D.length 0) f).Finite := by
  obtain ⟨g,hg,rfl⟩ := h
  have hp : 0 < D.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr D.nonzero)
  refine (hg.finite.image (fun t => t*D.length 0)).subset ?_
  rintro t ⟨ht,he⟩
  exact ⟨t/D.length 0,⟨⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩,he⟩,
    div_mul_cancel₀ _ hp.ne'⟩

lemma cycle_finite (D : Circuit n m) (g : Fin m → ℝ → Plane)
    (hg : ∀ i, Along R (D.legs i) (g i)) (l : ℕ) :
    (faults R (span D (l+1)) (cycle D g l)).Finite := by
  induction l with
  | zero => simpa only [cycle,span,Nat.zero_add,Finset.sum_range_one,Nat.cast_zero] using
      (hg 0).finite
  | succ l ih =>
    rw [show span D (l+1+1) = span D (l+1) + (D.legs (↑(l+1) : Fin m)).length 0 by
      exact Finset.sum_range_succ _ _,cycle]
    exact faults_glue ih (hg _).finite

lemma Follows.finite {D : Circuit n m} (h : Follows σ R D L f) :
    (faults R L f).Finite := by
  obtain ⟨hl,⟨g,hg,rfl⟩,_⟩ := h
  have hml : span D m = L := by
    rw [← hl,totalLength,span]
    exact (Fin.sum_univ_eq_sum_range (fun i => (D.legs (i : Fin m)).length 0) m).symm.trans
      (Finset.sum_congr rfl (fun i _ => by simp))
  have he := cycle_finite D g hg (m-1)
  rw [Nat.sub_add_cancel (NeZero.pos m),hml] at he
  exact he

theorem Follows.finite_sample {D : Circuit n m} (h : Follows σ R D L f)
    (P : Subdivision hn hR L) (i : Fin (P.n+1)) :
    (faults R L (fun t => sample P f t i)).Finite := by
  let u := (i.val:ℝ)*P.t
  refine ((faults_glue h.finite h.finite).image (fun x => x-u)).subset ?_
  rintro t ⟨ht,he⟩
  have hs := sample_time P ht i
  exact ⟨t+u,⟨⟨hs.1,hs.2.trans (sub_le_self _ P.pos.le)⟩,he⟩,add_sub_cancel_right t u⟩

theorem Follows.open_samples {D : Circuit n m} (h : Follows σ R D L f)
    (P : Subdivision hn hR L) :
    ∀ᵐ t ∂volume.restrict (Icc 0 L), t ∈ Ioo (0:ℝ) L ∧
      ∀ i, sample P f t i ∈ interior R.pts := by
  have hm (i : Fin (P.n+1)) : ∀ᵐ t ∂volume, t ∉ faults R L (fun t => sample P f t i) :=
    ae_iff.mpr (by simpa using (h.finite_sample P i).measure_zero volume)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_all_iff.mpr hm,
    (show ∀ᵐ t : ℝ ∂volume, t ≠ 0 from by simp [ae_iff]),
    (show ∀ᵐ t : ℝ ∂volume, t ≠ L from by simp [ae_iff])] with t ht h₀ hL hu
  exact ⟨⟨hu.1.lt_of_ne (Ne.symm h₀),hu.2.lt_of_ne hL⟩,
    fun i => Classical.byContradiction fun he => ht i ⟨hu,he⟩⟩

end FamilyCurve

/-- A choice of real periodic orbits, at physical speed, with each sample
and the cyclic order of all unerased observations registered. -/
structure PhysicalSamples (B : CircuitFamily n m k) (P : Subdivision hn hR B.L) (ℓ : ℝ)
    (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) where
  gap : ℝ
  fine : P.t < gap
  route : Fin k → ℝ → Plane
  physical : ∀ i, FamilyCurve.Follows gap R (B.circuits i) B.L (route i)
  clear : ∀ i, ∀ t ∈ Icc 0 B.L, Clear n ℓ (FamilyCurve.sample P (route i) t)
  ordered : ∀ E, Isolated E → Synced E (T E)

namespace PhysicalSamples
variable {B : CircuitFamily n m k} {P : Subdivision hn hR B.L} {Y : Mesh P} {Z : Slab}
    {ℓ : ℝ} {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (T E)} (A : PhysicalSamples B P ℓ T)

def origins (Y : Mesh P) : Mobile.Origins B Y ℓ where
  X i := FamilyCurve.sample P (A.route i)
  hX i := (FamilyCurve.sampled P (A.physical i).chain A.fine).1.continuousOn
  hx i := (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
    ⟨(FamilyCurve.sampled P (A.physical i).chain A.fine).2.1 t ht,A.clear i t ht⟩

def sites (he : Isolated E) (i : Fin k) (t : ℝ) :=
  fun l => FamilyCurve.sample P (A.route i) t ((A.ordered E he).sites l).val

def Passage (Y : Mesh P) (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (T E)) (i : Fin k) :=
  ∃ (he : Isolated E) (t : ℝ), t ∈ Ioo 0 B.L ∧ ∀ l, ¬ Y.nearTip ℓ (w l) ∧
    A.sites he i t l ∈ interior R.pts ∧ (Y.A.m (w l)).f (A.sites he i t l) ≠ 0

theorem no_passage (F : Mobile Y Z) {i : Fin k} (h : ¬A.Passage Y E w i) :
    (∫ t in Icc 0 B.L, F.registered A.ordered ℓ 0 E w ((A.origins Y).X i t)) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [(A.physical i).open_samples P] with t ht
  change F.registered A.ordered ℓ 0 E w ((A.origins Y).X i t) = 0
  by_cases he : Isolated E
  · simp only [Mobile.registered,dif_pos he]
    by_contra hg
    refine h ⟨he,t,ht.1,?_⟩
    intro l
    have hh : F.outside ℓ 0 (w l) (A.sites he i t l) ≠ 0 := fun h₀ =>
      hg (Finset.prod_eq_zero (Finset.mem_univ l) h₀)
    refine ⟨fun hn' => hh (if_pos hn'),ht.2 _,?_⟩
    have hm : (F.G.m 0 (w l)).f (A.sites he i t l) ≠ 0 := by
      intro h₀
      exact hh (by simp [Mobile.outside,h₀])
    exact F.G.support.self_of_nhds (w l) (subset_tsupport _ hm)
  simp only [Mobile.registered,dif_neg he]

theorem no_origin (F : Mobile Y Z) (hw : ∀ i, ¬ A.Passage Y E w i)
    (C : Cutoff) (x : space n) (s : ℝ) :
    Mobile.amount B F A.ordered (A.origins Y) C x E w s = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  exact (congrArg (· • _) (A.no_passage F (hw i))).trans (zero_smul ..)

end PhysicalSamples
end Polygon.Transfer.NormalForm.Sectors
