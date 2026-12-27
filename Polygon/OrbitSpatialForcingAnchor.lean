import Polygon.OrbitSpatialForcingTube

/-! # The launch disk controls a whole short time interval in both directions -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}


lemma TubeJet.enlarge (h : TubeJet u a t x r ε) (hb : ball x r ⊆ ball y R) :
    TubeJet u a t y R ε := by
  obtain ⟨φ,d,g,hφ,hc,hs,hu,hd,ha,hg,he,hv⟩ := h
  refine ⟨φ,d,g,hφ,hc,hs.trans hb,hu,hd,ha,hg,he,?_⟩
  filter_upwards [hv] with p hp hne
  exact hp (fun hm => hne (hb hm))

lemma TubeJet.continuous (h : TubeJet u a t x r ε) : ContinuousAt u t := by
  obtain ⟨_,_,_,_,_,_,_,_,hd,_⟩ := h
  exact hd.continuousAt

def massView (K : Body) (z : space n) (c : List (Fin n)) (i : Option (Fin n)) :
    Ambient →L[ℂ] Mass K :=
  (restrictWave K).comp (((-1:ℂ)^c.length) •
    (fold (room K) z i).comp (Region.pull (Path.iso z c)))

lemma massView_apply (K : Body) (z : space n) (c : List (Fin n)) (i : Option (Fin n))
    (f : Ambient) : massView K z c i f = restrictWave K (view K z c i f) := rfl

lemma TubeJet.anchor (h : TubeJet u a t (center x ξ t) r ε)
    (J : Lift z K x ξ c p v) (hi : diskChart z K p R i) (ht : r + |t| ≤ R) :
    DiskJet z K (view K z c i ∘ u) (view K z c i ∘ a) t ε := by
  have hb : ball (center x ξ t) r ⊆ ball (Path.iso z c p) R := by
    have h₁ : dist (center x ξ t) (Path.iso z c p) = |t| := by
      change dist (Ray.line x (unitDir ξ) t) _ = _
      rw [← J.line_eq,IsometryEquiv.dist_eq,Ray.line,dist_eq_norm,
        add_sub_cancel_left,norm_smul,J.direction,mul_one,Real.norm_eq_abs]
    intro y hy
    exact mem_ball.mpr ((dist_triangle y (center x ξ t) _).trans_lt
      ((add_lt_add_of_lt_of_le (mem_ball.mp hy) h₁.le).trans_le ht))
  exact (h.enlarge hb).in_disk hi le_rfl (Eventually.of_forall fun _ => ⟨rfl,rfl⟩)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
