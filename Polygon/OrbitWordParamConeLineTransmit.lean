import Polygon.OrbitWordParamConeLineMomentum

/-! # Nonstationary interior passage for the actual pair of developed images -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}


open Slab.Slice MeasureTheory
namespace Reflection

def leftImage (L : Reflection N) (z : space N) (x : Plane) :=
  Shear.Path.iso z (imageWord L.i L.e L.j) x
def rightImage (M : Reflection N) (z : space N) (w : Plane) :=
  Shear.Path.iso z (imageWord M.i M.e M.j).reverse w

lemma trail_left (L : Reflection N) (z : space N) (x y : Plane) :
    trail L.i z x y L.e L.j = dist y (leftImage L z x) := by
  unfold trail leftImage
  rw [Shear.Path.iso_reverse,← (Shear.Path.iso z (imageWord L.i L.e L.j)).dist_eq
    ((Shear.Path.iso z (imageWord L.i L.e L.j))⁻¹ y) x]
  have h₁ : ∀ (e : Plane ≃ᵢ Plane) (a : Plane), e (e⁻¹ a) = a := fun e => e.apply_symm_apply
  rw [h₁]

lemma trail_right (M : Reflection N) (z : space N) (y w : Plane) :
    trail M.i z y w M.e M.j = dist y (rightImage M z w) := dist_comm _ _

def linked (L M : Reflection N) (W V : Slab) (z : space N) (x w : Plane) (p q : ℝ)
    (f : Plane → ℂ) (T h : ℝ) (y : Plane) : ℂ :=
  f y * W.planar (trail L.i z x y L.e L.j) h p T * V.planar (trail M.i z y w M.e M.j) h q T

lemma linked_eq (L M : Reflection N) (W V : Slab) (z : space N) (x y w : Plane) (p q : ℝ)
    (f : Plane → ℂ) (T h : ℝ) :
    linked L M W V z x w p q f T h = integrand W V f T h (pair L M z x y w p q) := by
  funext a
  rw [linked,trail_left,trail_right]
  rfl

theorem transmit (hn : 3 ≤ N) (L M : Reflection N) {x y w : Plane} {p q : ℝ}
    (hT : 0 < T) (hp : 0 < p) (hq : 0 < q)
    (hL : trail L.i 0 x y L.e L.j = T) (hM : trail M.i 0 y w M.e M.j = T)
    (hneq : p ≠ q ∨ 2*T ≠ dist (leftImage L 0 x) (rightImage M 0 w)) :
    ∃ d ε : ℝ, 0 < d ∧ 0 < ε ∧
      ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
      Function.support f ⊆ Metric.closedBall y d →
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ z ∈ Metric.closedBall (0:space N) ε,
      ∀ x' ∈ Metric.closedBall x ε, ∀ w' ∈ Metric.closedBall w ε,
      ∀ p' ∈ Metric.closedBall p ε, ∀ q' ∈ Metric.closedBall q ε,
      ∀ U : Set Plane, Function.support f ⊆ U →
        ‖∫ u in U, linked L M W V z x' w' p' q' f T h u‖ ≤ C*h^k := by
  rw [trail_left] at hL
  rw [trail_right] at hM
  have hs : p ≠ q ∨ dist y (leftImage L 0 x) + dist y (rightImage M 0 w) ≠
      dist (leftImage L 0 x) (rightImage M 0 w) := by
    rwa [hL,hM,←two_mul]
  have ha := dist_pos.mp (hL.symm ▸ hT : 0 < dist y (leftImage L 0 x))
  have hb := dist_pos.mp (hM.symm ▸ hT : 0 < dist y (rightImage M 0 w))
  obtain ⟨d,hd,he⟩ := not_aligned (z:=pair L M 0 x y w p q) ha hb hp hq hs
  obtain ⟨ε,hε,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((continuous_focus hn L M x y w p q).tendsto (Metric.closedBall_mem_nhds _ hd))
  refine ⟨d/2,ε,half_pos hd,hε,fun W V f hf hsf k => ?_⟩
  obtain ⟨C,hC,hc⟩ := he W V f hf hsf T k
  refine ⟨C,hC,fun h hh z hz a ha c hc' r hr s hs U hU => ?_⟩
  have hzero : ∀ u ∉ U, linked L M W V z a c r s f T h u = 0 := by
    intro u hu
    have he : f u = 0 := by
      by_contra hn
      exact hu (hU (show u ∈ Function.support f from hn))
    simp only [linked,he,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U) hzero,linked_eq L M W V z a y]
  apply hc h hh
  apply hu (a:=(z,a,y,c,r,s))
  simp only [Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨hz,ha,Metric.mem_closedBall_self hε.le,hc',hr,hs⟩

end Reflection

end Polygon.Transfer.NormalForm.Sectors
