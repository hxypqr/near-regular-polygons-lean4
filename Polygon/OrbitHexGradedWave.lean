import Polygon.OrbitHexGradedModes
import Polygon.OrbitHexPhysicalBase

/-! Dual test displacements of the marked Fourier coordinates. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitMark OrbitFactor Dihedral DihedralGroup Module Finset
open scoped ComplexConjugate

def rect (z : ℂ) : Plane := !₂[z.re,z.im]

lemma plus_rect (z : ℂ) : plus (rect z) = z := by
  simp [plus,rect]
  rw [mul_comm,Complex.re_add_im]

lemma plus_inj : Function.Injective plus := by
  intro p q hp
  ext i
  fin_cases i
  · simpa [plus] using congrArg Complex.re hp
  · simpa [plus] using congrArg Complex.im hp

lemma inner_J (p q : Plane) : inner ℝ (J p) q = (conj (plus p) * plus q).im := by
  simp [J,Selection.turn,PiLp.inner_apply,Fin.sum_univ_two,plus]
  ring

def idx (i : Fin 6) := ZMod.finEquiv 6 i
def raw (w : Z) (u : ℂ) : Lists 6 :=
  WithLp.toLp 2 fun i => rect (ZMod.stdAddChar ((1-w) * idx i) * u)

lemma raw_apply (w : Z) (u : ℂ) (i : Fin 6) :
    plus (raw w u i) = ZMod.stdAddChar ((1-w) * idx i) * u := plus_rect _

lemma vertex_phase (i : Fin 6) : plus (vertex 6 i) = ZMod.stdAddChar (idx i) := by
  have he : posIdx (idx i) = i := (ZMod.finEquiv 6).symm_apply_apply i
  rw [phase,he,vertex_coords,Physical.r6]
  simp [plus,mul_comm]

lemma sum_character (w : Z) (u : ℂ) :
    (∑ i : Fin 6, ZMod.stdAddChar (w * idx i) * u) =
      if w = 0 then 6*u else 0 := by
  rw [← Finset.sum_mul]
  have h := Equiv.sum_comp (ZMod.finEquiv 6).toEquiv (fun a => ZMod.stdAddChar (a*w))
  simp only [mul_comm w]
  rw [show (∑ i : Fin 6, ZMod.stdAddChar (idx i * w)) =
      ∑ a : Z, ZMod.stdAddChar (a*w) from h,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 6),ZMod.card]
  split <;> simp

lemma raw_mem {w : Z} (hw : w ≠ 1) {u : ℂ} (hu : w = 0 → u.im = 0) : raw w u ∈ space 6 := by
  constructor
  · apply plus_inj
    rw [map_sum,map_zero]
    simp only [raw_apply,sum_character,if_neg (sub_ne_zero.mpr (Ne.symm hw))]
  · have he (i : Fin 6) :
        inner ℝ (J (vertex 6 i)) (raw w u i) = (ZMod.stdAddChar ((-w)*idx i) * u).im := by
      rw [inner_J,raw_apply,vertex_phase,← AddChar.map_neg_eq_conj,← mul_assoc,
        ← AddChar.map_add_eq_mul,show -idx i + (1-w) * idx i = -w * idx i by ring]
    change (∑ i, inner ℝ (J (vertex 6 i)) (raw w u i)) = 0
    simp only [he,← Complex.im_sum,sum_character,neg_eq_zero]
    split
    · rename_i h; simp [hu h]
    · rfl

def wave (w : Z) (u : ℂ) (hw : w ≠ 1) (hu : w = 0 → u.im = 0) : V :=
  ⟨raw w u,raw_mem hw hu⟩

lemma wave_read (w a : Z) (u : ℂ) (hw : w ≠ 1) (hu : w = 0 → u.im = 0) :
    coord 0 (ρ (r a) (wave w u hw hu)) = ZMod.stdAddChar (w*a) * u := by
  have he : idx (-posIdx a) = -a := by simp [idx,posIdx]
  rw [coord_rot,coord_apply]
  change ZMod.stdAddChar a * plus (raw w u (-posIdx a)) = _
  rw [raw_apply,he,← mul_assoc,← AddChar.map_add_eq_mul,
    show a + (1-w) * -a = w*a by ring]

lemma wave_mode (w k : Z) (u : ℂ) (hw : w ≠ 1) (hu : w = 0 → u.im = 0) :
    mode k (wave w u hw hu) = if k = w then u else 0 := by
  rw [mode_apply]
  simp only [wave_read,← mul_assoc,← AddChar.map_add_eq_mul,
    show ∀ a : Z, k * -a + w*a = a*(w-k) by intro a; ring,
    ← sum_mul,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 6),ZMod.card,
    sub_eq_zero,eq_comm (a:=w) (b:=k)]
  split <;> norm_num

end Polygon.Hexagon.Graded

