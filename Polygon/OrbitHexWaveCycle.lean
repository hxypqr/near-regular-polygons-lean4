import Polygon.OrbitHexWaveInverse
import Polygon.OrbitHexWaveMorse
import Polygon.OrbitWordPrincipal

/-! Passage from the cyclic seven-variable integral to the quadratic
normal chart, with the transported value computed on every sheet. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Quadratic
open Real Transfer OrbitMark Filter Topology MeasureTheory Set
open scoped ContDiff

def cyclic (l T s : Arms) (p : ℝ) (x : V) :=
  cyclicPhase l T (cuts s x) (heights x) (frequency p x)

def axes (l T : Arms) (u : ℝ) : Arms :=
  ![u + T 0 - l 2,u + T 0 - l 2 + T 1 - l 0,u]

theorem axes_eq (l T : Arms) (u : ℝ) :
    defect l T (axes l T u) 0 = 0 ∧ defect l T (axes l T u) 1 = 0 := by
  change l 2 - u + (u + T 0 - l 2) - T 0 = 0 ∧
    l 0 - (u + T 0 - l 2) + (u + T 0 - l 2 + T 1 - l 0) - T 1 = 0
  constructor <;> ring

variable {l s T : Arms} {p : ℝ}

lemma scales_positive (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p) (i : Fin 3) :
    0 < scales l s p i 0 := by
  rw [scales_zero hs,transverse]
  have ha := (hs i).1
  have hb := sub_pos.mpr (hs i).2
  have hc := ha.trans (hs i).2
  positivity

structure Chart (l T s : Arms) (p : ℝ) where
  g : V → V
  U : Set V
  inverse : Inverse (transform (scales l s p)) g
  regular : IsOpen U
  origin : 0 ∈ U
  change : ∀ (a : V → ℂ) (h : ℝ),
    (∫ x in g '' U, phase (cyclic l T s p x/h) * a x) =
      phase ((p * ((∑ i, l i) - ∑ i, T i))/h) *
        ∫ y, phase (Q y/h) * transport g U a y

theorem chart (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p)
    (h₀ : defect l T s 0 = 0) (h₁ : defect l T s 1 = 0) :
    Nonempty (Chart l T s p) := by
  have hd : (fderiv ℝ (transform (scales l s p)) 0).det ≠ 0 := by
    rw [transform_det (scales_smooth hs hp)]
    exact (Finset.prod_pos (fun i _ => scales_positive hs hp i)).ne'
  obtain ⟨g,hg⟩ := inverse_exists (transform_smooth (scales_smooth hs hp)) (transform_zero _) hd
  obtain ⟨U,ho,hz,he⟩ := hg.change (P := cyclic l T s p) (morse_phase hs hp h₀ h₁)
  exact ⟨g,U,hg,ho,hz,he⟩

def lengths (D : Circuit 6 3) (x : space 6) := fun i => (D.legs i).length x

theorem moving_chart (D : Circuit 6 3) (T : Arms) (u : ℝ)
    (hs : D.Cuts (axes (lengths D 0) T u)) (hp : 0 < p) :
    ∀ᶠ x in 𝓝 (0:space 6),
      Nonempty (Chart (lengths D x) T (axes (lengths D x) T u) p) := by
  have hc : ContinuousAt (lengths D) 0 :=
    continuousAt_pi.mpr (fun i => ((D.legs i).smooth (by decide)).continuousAt)
  have ha : ContinuousAt (fun l => axes l T u) (lengths D 0) := by
    rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact continuousAt_const.sub (continuous_apply (2:Fin 3)).continuousAt
    · exact ((continuousAt_const.sub (continuous_apply (2:Fin 3)).continuousAt).add
        continuousAt_const).sub (continuous_apply (0:Fin 3)).continuousAt
    · exact continuousAt_const
  have he : ∀ᶠ x in 𝓝 (0:space 6),
      ∀ i, axes (lengths D x) T u i ∈ Set.Ioo (0:ℝ) (lengths D x i) := by
    apply eventually_all.mpr
    intro i
    have hf := continuousAt_pi.mp (ha.comp hc) i
    exact (continuousAt_const.eventually_lt hf (hs i).1).and
      (hf.eventually_lt (continuousAt_pi.mp hc i) (hs i).2)
  filter_upwards [he] with x hx
  exact chart hx hp (axes_eq _ _ _).1 (axes_eq _ _ _).2

def unscaled (D : Circuit 6 3) (s : Arms) (η : Fin 3 → Bool) : ℝ :=
  (-1:ℝ)^(D.hits + ∑ i, (η i).toNat) *
    ∏ i, cone 6 (D.angle i (η i)) / √(s i * ((D.legs i).length 0 - s i))

theorem Chart.principal {D : Circuit 6 3} (C : Chart (lengths D 0) T s p)
    (hs : D.Cuts s) (hp : 0 < p) (η : Fin 3 → Bool)
    {a : V → ℂ} (ha : a 0 = ↑(unscaled D s η)) :
    transport C.g C.U a 0 = ↑(D.principal s η p) := by
  rw [C.inverse.transport_zero C.origin,ha]
  have hj := morse_det hs hp
  change (fderiv ℝ (transform (scales (lengths D 0) s p)) 0).det = _ at hj
  rw [hj,abs_of_nonneg (Real.sqrt_nonneg _),Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  unfold unscaled Circuit.principal
  ring

end Polygon.Hexagon.Packet.Quadratic
