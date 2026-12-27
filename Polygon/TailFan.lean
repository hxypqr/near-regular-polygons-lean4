import Polygon.TailAffine

/-! Reducing the heat extension to the real weak equations on a fixed fan. -/
noncomputable section
namespace Polygon.Tail
open OrbitMark
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

def AffineForms (hn : 3 ≤ n) (hR : Regular n R) : Prop :=
  ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : CompleteSpace F) (e : ℕ → E) (b : HilbertBasis ℕ ℂ F) (J : F →L[ℂ] E)
    (T : Fin n → Fan.Block F E), Orthonormal ℂ e ∧
    (∀ i, J (b i) = (invRoot R i:ℂ) • e i) ∧
    WeakModes hn hR (Fan.chart n) b (gramCLM J) (Fan.forms T)

theorem AffineForms.analytic (h : AffineForms hn hR) :
    AnalyticForms hn hR (Fan.chart n) := by
  obtain ⟨E,F,aE,iE,cE,aF,iF,cF,e,b,J,T,he,hJ,hw⟩ := h
  exact ⟨E,F,aE,iE,cE,aF,iF,cF,e,b,J,Fan.forms T,he,hJ,Fan.forms_zero T,Fan.analytic_forms T,hw⟩

theorem AffineForms.contours (h : AffineForms hn hR) : Contours hn hR (Fan.chart n) :=
  h.analytic.contours

theorem AffineForms.estimates (h : AffineForms hn hR) : Estimates hn hR :=
  h.contours.disks.estimates

end Polygon.Tail
