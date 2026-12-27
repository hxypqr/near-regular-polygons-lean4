import Polygon.OrbitHexWaveSommerfeldMaskMass

/-! Local L² row estimates on bounded physical supports. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter ContinuousLinearMap Real
open Transfer NormalForm.Cone NormalForm.Sectors NormalForm.Sectors.CutOrder
open scoped InnerProductSpace ComplexConjugate
variable {K : Body} {N : ℕ} {A : Layout N} {W : Slab} {C : Cutoff}
    {h t δ : ℝ} {T : Plane → Plane} {i j : Fin A.count} {L : Operators Ambient}
    {m u : FilterMask}

variable {B M : ℝ}

lemma cast_pinned {i : Fin A.count} {v : Ambient} {f : Plane → ℂ} (hs : A.Smooth)
    (hh : 0 < h) (hm : 0 ≤ M)
    (hc : √(volume.real (A.supports i)) * chiCost C ≤ B)
    (he : ∀ᵐ x ∂volume, v x = (A.supports i ∩ interior K.pts).indicator f x)
    (hb : ∀ x ∈ A.supports i ∩ interior K.pts, ‖f x‖ ≤ chiCost C / h * M) :
    ‖v‖ ≤ B / h * M := by
  have hn := chiCost_nonneg C
  refine (scalar_norm (hs.support i) inter_subset_left (by positivity) he hb).trans ?_
  change √(volume.real (A.supports i)) * (chiCost C / h * M) ≤ _
  rw [←mul_assoc,←mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hh.le) hm

theorem Acts.pinned_bound_left
    (hA : Acts (Region.slabKernel K W C h t δ T m) (L*m.multiplier))
    (hp : ∃ J, L*m.multiplier = padded K J)
    (hs : A.Smooth) (hh : 0 < h) (hd : δ ∈ Ioo 0 π) (hT : Measurable T)
    (hc : √(volume.real (A.supports i)) * chiCost C ≤ B)
    (v : Ambient) (hm : 0 ≤ M)
    (hb : ∀ x ∈ A.supports i ∩ interior K.pts, ∀ p : ℝ, C.chi 3 p ≠ 0 →
      ‖∫ y in interior K.pts, (W.test h p t).weakKernel δ (T x) (T y) * reject m u v y‖ ≤ M) :
    ‖((A.supportMask i).multiplier * L * reject m u) v‖ ≤ B / h * M :=
  cast_pinned hs hh hm hc (hA.pinned_left hp A i u v)
    (fun x hx => chi_left hh hd hT (reject m u v) x (hb x hx))

theorem Acts.pinned_bound_right
    (hA : Acts (Region.slabKernel K W C h t δ T (A.m j)) (L*(A.m j).multiplier))
    (hk : Controlled (Region.slabKernel K W C h t δ T (A.m j)))
    (hp : ∃ J, L*(A.m j).multiplier = padded K J)
    (hs : A.Smooth) (hh : 0 < h) (hd : δ ∈ Ioo 0 π) (hT : Measurable T)
    (hc : √(volume.real (A.supports j)) * chiCost C ≤ B)
    (hu : ∀ x, ∃ a : ℝ, u.f x = ↑a)
    (v : Ambient) (hm : 0 ≤ M)
    (hb : ∀ y ∈ A.supports j ∩ interior K.pts, ∀ p : ℝ, C.chi 3 p ≠ 0 →
      ‖∫ x in interior K.pts, conj ((W.test h p t).weakKernel δ (T x) (T y)) *
        reject (A.m i) u v x‖ ≤ M) :
    ‖adjoint (reject (A.m i) u * (L*(A.m j).multiplier)) v‖ ≤ B / h * M := by
  have hf (x) : ∃ a : ℝ, (A.m i).f x = ↑a := by
    obtain ⟨a,_,ha⟩ := hs.values i x
    exact ⟨a,ha⟩
  refine cast_pinned hs hh hm hc (hA.pinned_right hk hp hf hu v) ?_
  intro y hy
  obtain ⟨a,ha,he⟩ := hs.values j y
  rw [norm_mul,he,Complex.conj_ofReal,Complex.norm_real,Real.norm_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans
    (chi_right hh hd hT (reject (A.m i) u v) y (hb y hy))

end Polygon.Hexagon.Packet.Spectral.Window

