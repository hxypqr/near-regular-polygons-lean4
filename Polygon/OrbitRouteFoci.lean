import Polygon.OrbitRouteTimedTest
import Polygon.OrbitWordParamConeLineRoute

/-! # Uniform lower bound on the derivative of two adjacent moving phases -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard
open Cone Cone.Slab.Slice
variable {n k : ℕ} [NeZero n] {x : Fin (k+1) → Plane}
    {w : Fin (k+1) → List (Fin n)} {z : space n} {i : Fin (k+1)} {p q : ℝ}

def weightedPair (z : space n) (w : Fin (k+1) → List (Fin n))
    (x : Fin (k+1) → Plane) (i : Fin (k+1)) (p q : ℝ) (y : Plane) :=
  p * dist (Path.iso z (w i) y) (x (previous i)) +
    q * dist (Path.iso z (w (i+1)) (x (i+1))) y

def routeFoci (z : space n) (w : Fin (k+1) → List (Fin n))
    (x : Fin (k+1) → Plane) (i : Fin (k+1)) (p q : ℝ) : Foci :=
  (x i,Path.iso z (w i).reverse (x (previous i)),Path.iso z (w (i+1)) (x (i+1)),p,q)

lemma weightedPair_deriv (v : Plane)
    (ha : x i ≠ Path.iso z (w i).reverse (x (previous i)))
    (hb : x i ≠ Path.iso z (w (i+1)) (x (i+1))) :
    deriv (fun u : ℝ => weightedPair z w x i p q (x i + u • v)) 0 =
      inner ℝ (imbalance (routeFoci z w x i p q)) v := by
  have he (y : Plane) : weightedPair z w x i p q y =
      p * dist y (Path.iso z (w i).reverse (x (previous i))) +
      q * dist y (Path.iso z (w (i+1)) (x (i+1))) := by
    rw [weightedPair,dist_comm _ y,dist_eq_norm y (Path.iso z (w i).reverse _),
      reverse_length,←dist_eq_norm]
  simp_rw [he]
  refine (((dist_first ha v).const_mul p).add ((dist_first hb v).const_mul q)).deriv.trans ?_
  simp only [imbalance,routeFoci,p₁,p₂,Angular.unitDir,real_inner_smul_left,inner_add_left,
    dist_eq_norm,div_eq_mul_inv,mul_assoc]

namespace RouteGradient

abbrev Input (n k : ℕ) := space n × (Fin (k+1) → Plane) × ℝ × ℝ

def focus (w : Fin (k+1) → List (Fin n)) (i : Fin (k+1)) (u : Input n k) :=
  routeFoci u.1 w u.2.1 i u.2.2.1 u.2.2.2

lemma continuous_focus (hn : 3 ≤ n) :
    ContinuousAt (focus w i) (0,x,p,q) := by
  have ha (l : List (Fin n)) (j : Fin (k+1)) :
      ContinuousAt (fun u : Input n k => Path.iso u.1 l (u.2.1 j)) (0,x,p,q) :=
    (iso_joint hn (x i) (x j) l).continuousAt.comp
      (f:=fun u : Input n k => (u.1,u.2.1 i,u.2.1 j)) (x:=(0,x,p,q)) (by fun_prop)
  exact (show ContinuousAt (fun u : Input n k => u.2.1 i) (0,x,p,q) by fun_prop).prodMk
    ((ha _ _).prodMk ((ha _ _).prodMk
      (show ContinuousAt (fun u : Input n k => u.2.2) (0,x,p,q) by fun_prop)))

lemma imbalance_cont {a : Foci} {v : Plane} (h : Good v a) : ContinuousAt imbalance a := by
  have h₁ : Continuous (fun w : Foci => dist w.1 w.2.1) := by fun_prop
  have h₂ : Continuous (fun w : Foci => dist w.1 w.2.2.1) := by fun_prop
  have hp : Continuous p₁ := by unfold p₁; fun_prop
  have hq : Continuous p₂ := by unfold p₂; fun_prop
  exact ((hp.continuousAt.div h₁.continuousAt (dist_ne_zero.mpr h.1)).smul (by fun_prop)).add
    ((hq.continuousAt.div h₂.continuousAt (dist_ne_zero.mpr h.2.1)).smul (by fun_prop))

theorem uniform (hn : 3 ≤ n) (D : space n → Plane) (hd : ContinuousAt D 0)
    (h : Good (D 0) (routeFoci 0 w x i p q)) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ z ∈ Metric.closedBall (0:space n) ε, ∀ y ∈ Metric.closedBall x ε,
      ∀ a ∈ Metric.closedBall p ε, ∀ b ∈ Metric.closedBall q ε,
        Good (D z) (routeFoci z w y i a b) ∧
        δ ≤ |deriv (fun u : ℝ => weightedPair z w y i a b (y i + u • D z)) 0| := by
  let o : Input n k := (0,x,p,q)
  let f (u : Input n k) := inner ℝ (imbalance (focus w i u)) (D u.1)
  have hf : ContinuousAt (focus w i) o := continuous_focus hn
  have hi : ContinuousAt f o :=
    ((imbalance_cont h).comp (f:=focus w i) (x:=o) hf).inner
      (hd.comp (f:=Prod.fst) (x:=o) continuousAt_fst)
  have hp : 0 < |f o| := abs_pos.mpr h.2.2.2.2
  have hn' : ∀ᶠ u in 𝓝 o, Good (D 0) (focus w i u) := hf.eventually h.near
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hn'.and (hi.abs.eventually (lt_mem_nhds (half_lt_self hp))))
  refine ⟨ε,|f o|/2,hε,half_pos hp,fun z hz y hy a ha b hb => ?_⟩
  have hh : Good (D 0) (routeFoci z w y i a b) ∧ |f o|/2 < |f (z,y,a,b)| :=
    he (a:=(z,y,a,b)) (by
      simp only [o,Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
      exact ⟨hz,hy,ha,hb⟩)
  have hg := hh.1
  refine ⟨⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,abs_pos.mp ((half_pos hp).trans hh.2)⟩,?_⟩
  rw [weightedPair_deriv (D z) hg.1 hg.2.1]
  exact hh.2.le

end RouteGradient
end Polygon.Transfer.NormalForm.Sectors
