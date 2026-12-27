import Polygon.OrbitHexWaveEnergy

/-! Real scalar components of the complex Dirichlet cosine evolution. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real MeasureTheory Tail.Physical Spectral Tail

variable (K : Body) (r : ℂ →L[ℝ] ℝ)

def part : Mass K →L[ℝ] Sca :=
  (r.compLpL 2 volume).comp ((closed K).subtypeL.restrictScalars ℝ)

lemma part_ae (v : Mass K) : ∀ᵐ x ∂volume, part K r v x = r (v.val x) :=
  r.coeFn_compLpL v.val

lemma part_basis (i : ℕ) (c : ℂ) :
    part K r (c • basis K i) = r c • Tail.Physical.e K i := by
  apply Lp.ext
  filter_upwards [part_ae K r (c • basis K i),Lp.coeFn_smul c (basis K i).val,
    basis_mass K i,Lp.coeFn_smul (r c) (Tail.Physical.e K i)] with x hx ha hb hc
  change (basis K i).val x = _ at hb
  rw [hx,hc]
  change r ((c • (basis K i).val) x) = _
  rw [ha,Pi.smul_apply,hb,smul_eq_mul,mul_comm,← Complex.real_smul,map_smul]
  simp [mul_comm]

def propagate (t : ℝ) : Operators (Mass K) := (1/2:ℂ) • doubleCos K t

lemma propagate_basis (t : ℝ) (i : ℕ) :
    propagate K t (basis K i) = (↑(cos (t * speed K i)):ℂ) • basis K i := by
  rw [propagate,doubleCos,_root_.smul_apply,_root_.add_apply,U_basis,U_basis,
    ← add_smul,smul_smul]
  simp only [frequency,phase,neg_neg,neg_mul,Complex.ofReal_neg,
    Complex.ofReal_cos,Complex.cos]
  congr 1
  ring

lemma propagate_zero : propagate K 0 = 1 := by
  apply ext_basis
  intro i
  simp [propagate_basis]

lemma propagate_abs (t : ℝ) : propagate K |t| = propagate K t := by
  apply ext_basis
  intro i
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,propagate_basis,propagate_basis,neg_mul,Real.cos_neg]

end Polygon.Hexagon.Packet.Energy
