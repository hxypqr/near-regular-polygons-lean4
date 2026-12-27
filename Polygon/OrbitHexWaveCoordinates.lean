import Polygon.OrbitHexWaveFresnel
import Polygon.OrbitWordPhase

/-! Explicit Morse coordinates for the cyclic triple phase. No
implicit normal-form lemma or stationary phase approximation is used. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Quadratic
open Real Transfer OrbitMark Filter Topology
open scoped ContDiff

abbrev Arms := Fin 3 → ℝ

def coeff (s z : ℝ) := (radiusAt s z + s)⁻¹

def multiplier (l s p q z : ℝ) := √(2*(p * coeff s z + q * coeff (l-s) z))

def plus (a b : ℝ) := (a+b)/√2

def minus (a b : ℝ) := (a-b)/√2

def stretch (l s z f : Arms) (i : Fin 3) :=
  z i * multiplier (l i) (s i) (f i) (f (i+1)) (z i)

def defect (l T s : Arms) (i : Fin 3) := l (i-1) - s (i-1) + s i - T i

def normalCoords (l T s z f : Arms) : V :=
  ![stretch l s z f 0,stretch l s z f 1,stretch l s z f 2,
    plus (defect l T s 0) (f 0-f 2),plus (defect l T s 1) (f 1-f 2),
    minus (defect l T s 0) (f 0-f 2),minus (defect l T s 1) (f 1-f 2)]

lemma coeff_pos {s : ℝ} (hs : 0 < s) (z : ℝ) : 0 < coeff s z := by
  unfold coeff radiusAt
  positivity

lemma radius_split {s : ℝ} (hs : 0 < s) (z : ℝ) :
    radiusAt s z = s + z^2 * coeff s z := by
  have h : 0 < radiusAt s z + s := by unfold radiusAt;positivity
  have he : (radiusAt s z)^2 = s^2 + z^2 := sq_sqrt (by positivity)
  rw [coeff,← div_eq_mul_inv,← sub_eq_iff_eq_add',eq_div_iff h.ne']
  linarith

lemma multiplier_zero {l s : ℝ} (p : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) l) :
    multiplier l s p p 0 = √(transverse l s p) := by
  have h := hs.1
  have h' := sub_pos.mpr hs.2
  rw [multiplier,coeff,coeff,radius_axis h,radius_axis h',transverse]
  congr 1
  rw [← two_mul,← two_mul (l-s)]
  field_simp
  ring

lemma stretch_square {l s z f : Arms} (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i))
    (hf : ∀ i, 0 < f i) (i : Fin 3) :
    stretch l s z f i ^ 2 / 2 =
      f i * (radiusAt (s i) (z i) - s i) +
      f (i+1) * (radiusAt (l i - s i) (z i) - (l i - s i)) := by
  have hp := coeff_pos (hs i).1 (z i)
  have hq := coeff_pos (sub_pos.mpr (hs i).2) (z i)
  have hu := hf i
  have hv := hf (i+1)
  rw [stretch,multiplier,mul_pow,Real.sq_sqrt (by positivity),radius_split (hs i).1,
    radius_split (sub_pos.mpr (hs i).2)]
  ring

lemma plus_minus (a b : ℝ) : plus a b ^ 2 / 2 - minus a b ^ 2 / 2 = a * b := by
  rw [plus,minus,div_pow,div_pow,sq_sqrt (by norm_num)]
  ring


lemma Q_normal (l T s z f : Arms) :
    Q (normalCoords l T s z f) =
      stretch l s z f 0 ^ 2 / 2 + stretch l s z f 1 ^ 2 / 2 +
      stretch l s z f 2 ^ 2 / 2 + defect l T s 0 * (f 0-f 2) +
        defect l T s 1 * (f 1-f 2) := by
  rw [← plus_minus (defect l T s 0),← plus_minus (defect l T s 1)]
  norm_num [Q,sign,normalCoords,Fin.sum_univ_succ]
  ring

theorem phase_exact {l T s z f : Arms} (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i))
    (hf : ∀ i, 0 < f i) :
    cyclicPhase l T s z f = Q (normalCoords l T s z f) +
      f 2 * ((∑ i, l i) - ∑ i, T i) := by
  rw [Q_normal,stretch_square hs hf,stretch_square hs hf,stretch_square hs hf]
  norm_num [cyclicPhase,Fin.sum_univ_succ,defect,show (0:Fin 3)-1 = 2 by decide,
    show (2:Fin 3)-1 = 1 by decide,show (1:Fin 3)+1 = 2 by decide,show (2:Fin 3)+1 = 0 by decide]
  ring

theorem actual_phase (D : Circuit 6 3) (T s z f : Arms) (hs : D.Cuts s)
    (hf : ∀ i, 0 < f i) :
    ∀ᶠ x in 𝓝 (0 : space 6),
      let l := fun i => (D.legs i).length x
      cyclicPhase l T s z f = Q (normalCoords l T s z f) +
        f 2 * (totalLength D.legs x - ∑ i, T i) := by
  have he : ∀ᶠ x in 𝓝 (0 : space 6),
      ∀ i, s i ∈ Set.Ioo (0:ℝ) ((D.legs i).length x) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [((D.legs i).smooth (by decide)).continuousAt.eventually
      (lt_mem_nhds (hs i).2)] with x hx
    exact ⟨(hs i).1,hx⟩
  filter_upwards [he] with x hx
  exact phase_exact hx hf

end Polygon.Hexagon.Packet.Quadratic
