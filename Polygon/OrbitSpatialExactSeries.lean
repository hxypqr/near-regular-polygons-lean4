import Polygon.OrbitSpatialExactProduct
import Polygon.OrbitSpatialExactTimes

/-! # Smooth asymptotic coefficients on the genuine two-mask support

Each table is fixed once and for all, independently of the desired number
of terms, the deformation direction and the nested spectral bands. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Mesh
open CornerPlan
open scoped Classical
variable {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))} {u x : space N} {t s : ℝ}

variable {i : Fin (S.degree+1)}

def vertexBox (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (a : ℝ) :=
  supportBox (Y.A.edge (w i)) (Y.A.supports (w (previous i))) (Y.A.supports (w i)) a

structure VertexSeries (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (i : Fin (S.degree+1)) where
  a : ℝ
  A : ℕ → SceneDomain N → ℂ
  pos : 0 < a
  regular : ∀ k, Jet.Uniform (closure (Y.vertexBox S w i a)) (fun _ => A k)
  initial : ∀ v ∈ Y.vertexBox S w i a,
    A 0 v = vertexLead (Y.slotApertures Z S i) (Y.A.edge (w i)) v
  error : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ Y.vertexBox S w i a,
    ∀ h p t : ℝ, p/h ≠ 0 →
      |p/h|^(k+1) * ‖wallError (Y.slotApertures Z S i) (Y.A.edge (w i)) A k h p t v‖ ≤ M

theorem Shielded.series (H : Y.Shielded Z S w i) : Nonempty (Y.VertexSeries Z S w i) := by
  obtain ⟨d,V,hw,hv,he⟩ := H
  obtain ⟨a,A,R,ha,hA,hR,h₀,hr⟩ := supportBox_symbol (i:=Y.A.edge (w i)) hn
    (Y.fine.smooth.support (w (previous i))).isCompact
    (Y.fine.smooth.support (w i)).isCompact hv hw he
  refine ⟨a,A,ha,hA,h₀,fun k => ?_⟩
  obtain ⟨M,hM,hm⟩ := (hR k).scaled_bound k 0
  refine ⟨M,hM,fun v hv h p t hp => ?_⟩
  rw [hr k v hv h p t hp]
  simpa only [norm_iteratedFDeriv_zero] using hm (p/h) v (subset_closure hv)

namespace VertexSeries
variable (V : Y.VertexSeries Z S w i)

/-- A Borel representative of the smooth coefficient, used only under
the corresponding masks. -/
def coeff (k : ℕ) := (closure (Y.vertexBox S w i V.a)).piecewise (V.A k) (fun _ => 0)

lemma coeff_eq (k : ℕ) {v : SceneDomain N} (hv : v ∈ Y.vertexBox S w i V.a) :
    V.coeff k v = V.A k v := by
  rw [coeff,piecewise_eq_of_mem _ _ _ (subset_closure hv)]

lemma measurable_coeff (k : ℕ) : Measurable (V.coeff k) :=
  ContinuousOn.measurable_piecewise (fun v hv =>
    ((V.regular k).smooth 0 v hv).continuousAt.continuousWithinAt)
    continuousOn_const isClosed_closure.measurableSet

def packetAt (k : ℕ) (z : space N) (h t : ℝ) (x y : Plane) (p : ℝ) :=
  phase (p/h * (cornerTime z (Y.A.edge (w i)) x y - t)) *
    Slab.symbol (fun j => V.coeff j (z,x,y)) k (p/h)

lemma packet_measurable (k : ℕ) (z : space N) (h t : ℝ) :
    Measurable (fun q : (Plane × Plane) × ℝ => V.packetAt k z h t q.1.1 q.1.2 q.2) := by
  unfold packetAt Slab.symbol
  refine Measurable.mul ?_ (Finset.measurable_sum _ (fun j _ => Measurable.mul ?_
    ((V.measurable_coeff j).comp (measurable_const.prodMk measurable_fst))))
  · unfold phase cornerTime
    fun_prop
  · fun_prop

lemma packet_error (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ x ∈ Y.A.supports (w (previous i)), x ∈ interior K.pts →
      ∀ y ∈ Y.A.supports (w i), y ∈ interior K.pts →
      ∀ h : ℝ, 0 < h → ∀ p : ℝ, b ≤ |p| → ∀ t : ℝ,
        ‖wallKernel (Y.slotApertures Z S i) (Y.A.edge (w i)) z x y h p t -
          V.packetAt k z h t x y p‖ ≤ M*h^(k+1) := by
  obtain ⟨M,hM,hm⟩ := V.error k
  refine ⟨M/b^(k+1),by positivity,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:space N) V.pos] with z hz
  intro K G x hx hx' y hy hy' h hh p hp t
  have hu : (z,x,y) ∈ Y.vertexBox S w i V.a :=
    ⟨⟨hz,hx,hy⟩,siteScene_inside G hx' hy'⟩
  let f := phase (p/h * (cornerTime z (Y.A.edge (w i)) x y - t))
  have hf : f ≠ 0 := Complex.exp_ne_zero _
  have hq := div_ne_zero (abs_pos.mp (hb.trans_le hp)) hh.ne'
  have he := hm _ hu h p t hq
  unfold wallError at he
  have eq (a b : ℂ) : ‖a - f*b‖ = ‖f⁻¹*a-b‖ := by
    have h₁ : ‖f‖ = 1 := norm_phase _
    calc
      _ = ‖f⁻¹ * (a - f*b)‖ := by rw [norm_mul,norm_inv,h₁,inv_one,one_mul]
      _ = _ := by rw [mul_sub,inv_mul_cancel_left₀ hf]
  simp only [packetAt,V.coeff_eq _ hu]
  rw [eq]
  exact Beam.scale_rapid hb hh hp (norm_nonneg _) (k+1) he

end VertexSeries

end Mesh
end Polygon.Transfer.NormalForm.Sectors
