import Polygon.OrbitRouteMovingPhysical
import Polygon.OrbitWordParamConeJetPacketGate

/-! # A moving chart at the terminal vertex and the physical odd pairing -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Wall
open Real Filter Topology Set MeasureTheory Metric OrbitMark Tail.Fan Cone Hexagon.Packet.Spectral
open Shear.Billiard
variable {n : ℕ} [NeZero n] {K Q : Body} {z : space n} {i j : Fin n}
    {p x c : Plane} {r R : ℝ}



open Coherent Coherent.Moving

theorem folded_chart (hf : diskChart z K x r (some j))
    {e : Bool} (he : j = side i e) :
    FoldedDisk z K i e x r ∧
      ∀ g : Plane → ℂ, Function.support g ⊆ ball x r → Covered z K i e g := by
  subst j
  obtain ⟨p,hp,hpx,ht⟩ := hf
  constructor
  · intro q hq
    obtain ⟨hk,_,hr,_⟩ := ht q hq
    refine ⟨(le_or_gt (face z (side i e) q) 1).imp hk.mpr (fun h => interior_subset (hr.mpr h)),?_⟩
    have h₀ : mirror z i e p = p := reflect_fixed hp
    have h₁ : dist (mirror z i e q) p = dist q p := by
      exact (congrArg (dist (mirror z i e q)) h₀.symm).trans ((mirror z i e).dist_eq q p)
    linarith [dist_triangle q p (mirror z i e q),dist_comm p (mirror z i e q),
      dist_triangle q x p,dist_comm x p,mem_ball.mp hq,mem_ball.mp hpx]
  intro g hs y hy
  obtain ⟨hk,hi,hr,hb⟩ := ht y (hs hy)
  rcases lt_trichotomy (face z (side i e) y) 1 with h|h|h
  · exact .inl ⟨hi.mpr h,fun h' => h.not_gt (hr.mp h')⟩
  · exact .inr (.inr (hb ⟨subset_closure (hk.mpr h.le),fun h' => h.not_lt (hi.mp h')⟩).2)
  exact .inr (.inl ⟨fun h' => h.not_gt (hi.mp h'),hr.mpr h⟩)

def InChart (z : space n) (K : Body) (i : Fin n) (e : Bool) (x : Plane) (r : ℝ) :
    Option (Fin n) → Prop
  | none => ball x r ⊆ interior K.pts
  | some j => j = side i e ∧ FoldedDisk z K i e x r ∧
      ∀ g : Plane → ℂ, Function.support g ⊆ ball x r → Covered z K i e g

theorem inChart {l : Option (Fin n)} (H : Arena z K) (hf : diskChart z K x r l)
    (hc : Q.pts = NormalForm.Sectors.corner (displaced z) i c R)
    (hg : Agreement K Q c R) (hd : dist x c + r ≤ R) :
    ∃ e, InChart z K i e x r l := by
  cases l with
  | none => exact ⟨false,hf⟩
  | some j =>
    have hf' := hf
    obtain ⟨p,hp,hpx,_⟩ := hf'
    have hh : dist p c < R := by linarith [dist_triangle p x c,mem_ball.mp hpx]
    obtain ⟨e,he⟩ := incident H hp hc hg hh
    exact ⟨e,he,folded_chart hf he⟩

variable {l : Option (Fin n)} {e : Bool} {V : Region}

lemma fold_pair (hV : V.pts = K.pts) (hz : InChart z K i e x r l)
    {A F g : Plane → ℂ} {v : Ambient} (hv : ⇑v =ᵐ[volume] g)
    (hs : Function.support g ⊆ ball x r)
    (he : EqOn F A (interior K.pts))
    (ho : ∀ p, F (mirror z i e p) = -F p)
    (hi : Integrable (fun p => F p*g p)) :
    (∫ p in interior K.pts, A p * fold V z l v p) = ∫ p, F p*g p := by
  cases l with
  | none =>
    change ball x r ⊆ interior K.pts at hz
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=interior K.pts)
      (f:=fun p => F p*g p) (fun p hp => by
        rw [show g p = 0 from by_contra fun h => hp (hz (hs h)),mul_zero])]
    let D := Charts.mask (interior V.pts) isOpen_interior.measurableSet
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
      ae_restrict_of_ae hv,ae_restrict_of_ae (D.clip_ae v)] with p hp hp' he'
    change A p * D.clip v p = F p * g p
    rw [he hp,he',hp']
    change A p * ((interior V.pts).indicator (fun _ => (1:ℂ)) p * g p) = _
    rw [hV,indicator_of_mem hp,one_mul]
  | some j =>
    obtain ⟨rfl,_,hc⟩ := hz
    rw [odd_integral isOpen_interior.measurableSet _ (mirror_involutive z i e) he ho (hc g hs) hi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
      ae_restrict_of_ae hv,ae_restrict_of_ae ((Region.preserving (mirror z i e)).quasiMeasurePreserving.ae hv),
      ae_restrict_of_ae (V.oddPart_ae (mirror z i e) v)] with p hp hp' hr he'
    change A p * V.oddPart (mirror z i e) v p = _
    rw [he',hV,indicator_of_mem hp,hp']
    change v (mirror z i e p) = g (mirror z i e p) at hr
    rw [hr]

end Polygon.Transfer.NormalForm.Sectors.Wall
