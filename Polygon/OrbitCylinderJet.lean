import Polygon.OrbitCylinderMotion
import Polygon.OrbitCylinderPeriod
import Polygon.OrbitCylinderRow

/-! # Identifying the strip numerator from the first jet of a word -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark OrbitMark.Closing Mirror.Cylinder Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {A : Piece n → Prop}

def Printed (i : Fin n) (W : Word ↥(space n)) : Prop :=
  ∀ b : ℕ, W.wind (0,b) = (Path.atom (stairs i (2*n)))^(2*b)

lemma full_period (hn : 5 ≤ n) (i : Fin n) (x : space n) (b : ℕ) :
    Develops x ((Path.atom (stairs i (2*n)))^(2*b))
      (fun t : ℝ => Path.iso (t • x) (stairs i (2*(2*n*b)))) := by
  have ha := (Path.develops (by omega : 3 ≤ n) (stairs_translation hn i) x).zpow
    ((2*b:ℕ):ℤ)
  rw [zpow_natCast,zpow_natCast] at ha
  rw [show 2*n*b = n*(2*b) by ring]
  simp_rw [stairs_power]
  exact ha

omit [NeZero n] in
lemma derivative_point (i : Fin n) (x : space n) :
    HasDerivAt (fun t : ℝ => point i (t • x)) (OrbitMark.read i x) 0 := by
  simpa only [point,map_smul,one_smul] using
    (((hasDerivAt_id' (0:ℝ)).smul_const (OrbitMark.read i x)).const_add (vertex n i))

theorem strip_of_printed (hn : 5 ≤ n) (h₃ : 3 ≤ n) (L : Label n A)
    (hc : L.chord = false) (hw : Printed L.j L.word) : L.Strip h₃ := by
  intro b _ x
  let i := L.j
  let l := 2*n*b
  let S := Path.atom (stairs i (2*n)) ^ (2*b)
  have h : L.word.eval (0,b) = S := by
    have ht := L.word.eval_wind (0,b)
    simp only [Int.cast_zero,Int.cast_natCast] at ht
    exact ht.trans (hw b)
  have he : (stop L.chord L.j) = i+1 := by rw [hc];rfl
  have hd : Develops x S (fun t : ℝ => Path.iso (t • x) (stairs i (2*l))) :=
    full_period hn i x b
  have hz : ((2*l:ℕ):Fin n) = 0 := by
    unfold l
    rw [show 2*n*b = n*(2*b) by ring,block_cast]
  have hp (j : Fin n) : point j 0 = vertex n j := by simp [point]
  have hu : vertex n (i+1) - vertex n i + S.v = displacement i l := by
    have hu := telescope i (2*l) 0
    have hb := hd.base (vertex n (i+1))
    rw [zero_smul] at hb
    rw [hz,add_zero,hp,hp,hb,total_base hn] at hu
    rw [← hu]
    abel
  have dv := (hd.first _ _ (derivative_point (i+1) x)).sub (derivative_point i x)
  have ds := stairs_deriv hn i x (2*l)
  rw [hz,add_zero] at ds
  have hv := dv.unique ds
  rw [zero_smul,hp] at hv
  rw [Label.numerator,h,he,Segment.numerator_apply,hu,← stairs_project hn h₃ i x l,← hv]
  change inner ℝ _ (OrbitMark.read (i+1) x - OrbitMark.read i x + _ + _) = _
  congr 1
  abel

end Polygon.Transfer.Shear.Core

