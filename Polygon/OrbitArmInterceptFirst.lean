import Polygon.OrbitArmInterceptLaunch
import Polygon.OrbitArmRealized
import Polygon.OrbitBandFirstOnly
import Polygon.OrbitShearPathLabel

/-! # The first variation on the actual reflection list

The artificial side-zero reflection fixes the initial vertex at every
deformation. Thus the length can be differentiated in the unfolded
coordinates even though that first letter is absent in the physical word. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real Filter Topology OrbitMark OrbitMark.Closing
variable {n a b : ℕ} [NeZero n] {c : Bool} {W : Word ↥(space n)}
  {K : Body} {A : Piece n → Prop}

def itinerary (n : ℕ) [NeZero n] (c : Bool) (a b : ℕ) : List (Fin n) :=
  if c then Arms.chord a b else Arms.side a b

theorem Realized.exists_leg (H : Realized c W) (hn : 5 ≤ n) (hK : Regular n K)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ L : Leg n, L.word = itinerary n c a b ∧ Billiard.Trajectory K L 0 ∧
      Fits c (0:Fin n) W a b L := by
  cases c
  · exact side_fits hn hK ha hb H.wind
  · exact chord_fits hn hK ha hb H.wind

def Realized.leg (H : Realized c W) (hn : 5 ≤ n) (hK : Regular n K)
    (hb : 0 < b) (a : ℕ) : Leg n :=
  (H.exists_leg hn hK (show 0 < max a 1 by omega) hb).choose

lemma Realized.leg_spec (H : Realized c W) (hn : 5 ≤ n) (hK : Regular n K)
    (hb : 0 < b) (ha : 0 < a) :
    let L := H.leg hn hK hb a
    L.word = itinerary n c a b ∧ Billiard.Trajectory K L 0 ∧ Fits c (0:Fin n) W a b L := by
  unfold leg
  simp only [max_eq_left (show 1 ≤ a from ha)]
  exact (H.exists_leg hn hK ha hb).choose_spec

lemma unfolded_length {L : Leg n} (hf : Fits c (0:Fin n) W a b L)
    (hw : L.word = itinerary n c a b) (x : space n) (t : ℝ) :
    L.length (t • x) =
      ‖Path.iso (t • x) (physicalWord n c a b) (endpoint x (stop c 0) t) -
        endpoint x 0 t‖ := by
  have hs : Path.iso (t • x) (physicalWord n c a b) =
      Path.sheet c 0 (t • x) * Path.iso (t • x) L.word := by
    rw [hw]
    cases c
    · rfl
    · simp [Path.sheet,physicalWord,itinerary]
  rw [Leg.length,hf.finish,hf.start,moved_endpoint,← Path.iso_move,
    ← Path.point_line,← Path.point_line,hs]
  conv_rhs =>
    rw [← dist_eq_norm]
    arg 2
    rw [← Path.sheet_fixes c 0 (t • x)]
  rw [← dist_eq_norm]
  exact ((Path.sheet c 0 (t • x)).dist_eq _ _).symm

lemma square_first (H : Realized c W) (ha : 0 < a) (hb : 0 < b) {L : Leg n}
    (hf : Fits c (0:Fin n) W a b L) (hw : L.word = itinerary n c a b) (x : space n) :
    HasDerivAt (fun t : ℝ => L.length (t • x)^2)
      (2 * (W.eval (a,b)).numerator (vertex n (stop c 0)-vertex n 0)
        (vertex n (stop c 0)) (read (stop c 0)-read 0).toLinearMap x) 0 := by
  have hd := H.motion a b ha hb x
  have hh := ((hd.first _ _ (endpoint_first x (stop c 0))).sub (endpoint_first x 0)).norm_sq
  simp_rw [unfolded_length hf hw]
  rw [Segment.numerator_apply]
  simp only [ContinuousLinearMap.coe_coe,sub_apply]
  have hv := W.eval_wind (a,b)
  simp only [Int.cast_natCast] at hv
  rw [hv]
  simp only [Pi.sub_apply,hd.base,endpoint_zero] at hh
  convert hh using 1
  congr 2 <;> abel

theorem first (D : Label n A) (hn : 5 ≤ n) (hj : D.j = 0)
    (H : Realized D.chord D.word)
    (hw : ∀ a, 0 < a → (D.leg a).word = itinerary n D.chord a D.b) : D.First := by
  intro a ha x
  have hf := D.fits a ha
  rw [hj] at hf
  have he' : HasDerivAt (fun s : ℝ => (D.leg a).length (s • x) ^ 2)
      (2 * D.numerator (a,D.b) x) 0 := by
    rw [Label.numerator,hj]
    exact square_first H ha D.positive hf (hw a ha) x
  have h := (((D.leg a).smooth (by omega)).differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasFDerivAt (D.leg a).length (fderiv ℝ (D.leg a).length 0) ((0:ℝ) • x) :=
    by rwa [zero_smul]
  have hu := hd.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const x)
  rw [one_smul] at hu
  have hh := ((hu.pow 2).unique he')
  simp only [Nat.cast_ofNat,show 2-1 = (1:ℕ) from rfl,pow_one,Function.comp_apply,zero_smul] at hh
  obtain ⟨he₁,he₂⟩ := D.recover hn ha
  rw [Label.form,LinearMap.smul_apply,smul_eq_mul,he₁,he₂]
  convert! hu using 1
  have hl := (D.root hn a).1
  unfold Label.len at *
  field_simp
  linarith

end Polygon.Transfer.Shear.Core.Arms
