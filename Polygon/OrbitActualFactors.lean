import Polygon.OrbitActualCycles
import Polygon.OrbitActualExtension

/-! Smooth factors for the full signed physical product, including the vertex series. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open CornerPlan
open scoped Classical ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h ρ d : ℝ} {K : Body}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}
variable {i : Fin (S.degree+1)} {p : ℝ} {x y : Plane}

def VertexSeries.extended (V : Y.VertexSeries Z S w i) (k : ℕ) (h p : ℝ)
    (v : SceneDomain N) :=
  ∑ j ∈ Finset.range (k+1), (Complex.I * (h:ℂ) / (p:ℂ))^j * V.A j v

lemma VertexSeries.extended_eq (V : Y.VertexSeries Z S w i) (k : ℕ) (h p : ℝ)
    {v : SceneDomain N} (hv : v ∈ Y.vertexBox S w i V.a) :
    V.extended k h p v = Slab.symbol (fun j => V.coeff j v) k (p/h) := by
  simp [extended,Slab.symbol,V.coeff_eq _ hv,div_div_eq_mul_div]

lemma VertexSeries.extended_zero (V : Y.VertexSeries Z S w i) (k : ℕ) (p : ℝ)
    {v : SceneDomain N} (hv : v ∈ Y.vertexBox S w i V.a) :
    V.extended k 0 p v = vertexLead (Y.slotApertures Z S i) (Y.A.edge (w i)) v := by
  rw [extended,Finset.sum_range_succ']
  simp [V.initial _ hv]

lemma VertexSeries.extended_smooth (V : Y.VertexSeries Z S w i) (k : ℕ) (h : ℝ)
    (hp : 0 < p) {v : SceneDomain N} (hv : v ∈ closure (Y.vertexBox S w i V.a)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × SceneDomain N => V.extended k q.1 q.2.1 q.2.2)
      (h,p,v) := by
  have hp' : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × SceneDomain N =>
      Complex.I * (q.1:ℂ) / (q.2.1:ℂ)) (h,p,v) :=
    by
      simp only [div_eq_mul_inv]
      exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        contDiffAt_fst)).mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
          contDiffAt_snd.fst).inv hp')
  unfold extended
  apply ContDiffAt.sum
  intro j _
  exact (hq.pow _).mul (((V.regular j).smooth 0 v hv).comp _ contDiffAt_snd.snd)

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (J : Finset (Fin (S.degree+1))) (V : Y.SeriesBundle Z S w J)
    (l : Fin (S.degree+1) → Beam.Image) {i : Fin (S.degree+1)}

def extendedFactor (k : ℕ) (z : space N) (h : ℝ) : Pulse S :=
  fun i x y p => if hi : i ∈ J then
    Beam.sign (l i) * (Y.slotApertures Z S i).extension (half_pos P.pos)
      (h,trail (Y.A.edge (w i)) z x y (l i).1 (l i).2,p)
  else (V i hi).extended k h p (z,x,y)

def principalFactor (z : space N) : Pulse S :=
  fun i x y p => if i ∈ J then
    let D := trail (Y.A.edge (w i)) z x y (l i).1 (l i).2
    Beam.sign (l i) * (outgoingFactor p * ((Y.slotApertures Z S i).strip D / (√D:ℂ)))
  else vertexLead (Y.slotApertures Z S i) (Y.A.edge (w i)) (z,x,y)

def FactorSite (z : space N) (i : Fin (S.degree+1)) (x y : Plane) :=
  if hi : i ∈ J then
    P.t/2 ≤ trail (Y.A.edge (w i)) z x y (l i).1 (l i).2
  else (z,x,y) ∈ Y.vertexBox S w i (V i hi).a

lemma extendedFactor_eq (k : ℕ) (hh : 0 < h) (hp : 0 < p)
    (hx : Y.FactorSite Z S w J V l z i x y) :
    Y.extendedFactor Z S w J V l k z h i x y p = Y.classicalFactor Z S w J V l k z h i x y p := by
  by_cases hi : i ∈ J
  · simp only [FactorSite,dif_pos hi] at hx
    simp only [extendedFactor,classicalFactor,dif_pos hi,extension_eq _ _ hh hx hp]
  simp only [FactorSite,dif_neg hi] at hx
  simp only [extendedFactor,classicalFactor,dif_neg hi,(V i hi).extended_eq _ _ _ hx]

lemma extendedFactor_zero (k : ℕ) (hp : 0 < p)
    (hx : Y.FactorSite Z S w J V l z i x y) :
    Y.extendedFactor Z S w J V l k z 0 i x y p = Y.principalFactor Z S w J l z i x y p := by
  by_cases hi : i ∈ J
  · simp only [FactorSite,dif_pos hi] at hx
    simp only [extendedFactor,principalFactor,dif_pos hi,if_pos hi,extension_zero _ _ hx hp]
  simp only [FactorSite,dif_neg hi] at hx
  simp only [extendedFactor,principalFactor,dif_neg hi,if_neg hi,(V i hi).extended_zero _ _ hx]

def ClosedSite (z : space N) (i : Fin (S.degree+1)) (x y : Plane) :=
  if hi : i ∈ J then
    P.t/2 ≤ trail (Y.A.edge (w i)) z x y (l i).1 (l i).2
  else (z,x,y) ∈ closure (Y.vertexBox S w i (V i hi).a)

lemma FactorSite.closed (hx : Y.FactorSite Z S w J V l z i x y) :
    Y.ClosedSite Z S w J V l z i x y := by
  unfold FactorSite at hx
  unfold ClosedSite
  split at hx <;> rename_i hi
  · rwa [dif_pos hi]
  rw [dif_neg hi]
  exact subset_closure hx

lemma extendedFactor_smooth (k : ℕ) (h : ℝ) (hp : 0 < p)
    (hx : Y.ClosedSite Z S w J V l 0 i x y) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × SceneDomain N =>
      Y.extendedFactor Z S w J V l k q.2.2.1 q.1 i q.2.2.2.1 q.2.2.2.2 q.2.1)
      (h,p,0,x,y) := by
  by_cases hi : i ∈ J
  · simp only [ClosedSite,dif_pos hi] at hx
    simp only [extendedFactor,dif_pos hi]
    have ht := trail_smooth hn ((half_pos P.pos).trans_le hx)
    let T := fun q : ℝ × ℝ × SceneDomain N =>
      (q.1,trail (Y.A.edge (w i)) q.2.2.1 q.2.2.2.1 q.2.2.2.2 (l i).1 (l i).2,q.2.1)
    have htr := ContDiffAt.comp (h,p,0,x,y)
      (f:=fun q : ℝ × ℝ × SceneDomain N => q.2.2)
      (g:=fun v : SceneDomain N =>
        trail (Y.A.edge (w i)) v.1 v.2.1 v.2.2 (l i).1 (l i).2) ht contDiffAt_snd.snd
    have ht' : ContDiffAt ℝ ∞ T (h,p,0,x,y) :=
      contDiffAt_fst.prodMk (htr.prodMk contDiffAt_snd.fst)
    exact contDiffAt_const.mul (((Y.slotApertures Z S i).extension_smooth
      (half_pos P.pos) (T (h,p,0,x,y)) hp).comp _ (f:=T) ht')
  simp only [ClosedSite,dif_neg hi] at hx
  simp only [extendedFactor,dif_neg hi]
  exact (V i hi).extended_smooth k h hp hx

def extendedProduct (k : ℕ) (z : space N) (h : ℝ) (v : CycleSpace S.degree) :=
  ∏ i, Y.extendedFactor Z S w J V l k z h i (v.1 (previous i)) (v.1 i) (v.2 i)

def zeroProduct (z : space N) (v : CycleSpace S.degree) :=
  ∏ i, Y.principalFactor Z S w J l z i (v.1 (previous i)) (v.1 i) (v.2 i)

lemma extendedProduct_zero (k : ℕ) {v : CycleSpace S.degree} (hp : ∀ i, 0 < v.2 i)
    (hx : ∀ i, Y.FactorSite Z S w J V l z i (v.1 (previous i)) (v.1 i)) :
    Y.extendedProduct Z S w J V l k z 0 v = Y.zeroProduct Z S w J l z v := by
  apply Finset.prod_congr rfl
  intro i _
  exact Y.extendedFactor_zero Z S w J V l k (hp i) (hx i)

lemma extendedProduct_smooth (k : ℕ) (h : ℝ) {v : CycleSpace S.degree} (hp : ∀ i, 0 < v.2 i)
    (hx : ∀ i, Y.ClosedSite Z S w J V l 0 i (v.1 (previous i)) (v.1 i)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × space N × CycleSpace S.degree =>
      Y.extendedProduct Z S w J V l k q.2.1 q.1 q.2.2) (h,0,v) := by
  unfold extendedProduct
  apply contDiffAt_prod
  intro i _
  let T := fun q : ℝ × space N × CycleSpace S.degree =>
    (q.1,q.2.2.2 i,q.2.1,q.2.2.1 (previous i),q.2.2.1 i)
  have ht : ContDiffAt ℝ ∞ T (h,0,v) := by unfold T;fun_prop
  exact (Y.extendedFactor_smooth Z S w J V l k h (hp i) (hx i)).comp _ (f:=T) ht

end Polygon.Transfer.NormalForm.Sectors.Mesh
