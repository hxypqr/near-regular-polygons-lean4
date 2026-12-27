import Polygon.OrbitWordParamConeLineTest

/-! # The local estimate for two unfolded polygonal legs -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}


open Cone.Slab.Slice

structure Reflection (N : ℕ) where
  i : Fin N
  e : Bool
  j : ℤ

namespace Reflection

def pair (L M : Reflection N) (z : space N) (x y w : Plane) (p q : ℝ) : Foci :=
  (y, Shear.Path.iso z (imageWord L.i L.e L.j) x,
    Shear.Path.iso z (imageWord M.i M.e M.j).reverse w,p,q)

def product (L M : Reflection N) (W V : Slab) (z : space N) (x y w v : Plane)
    (p q : ℝ) (f : ℝ → ℂ) (T h : ℝ) :=
  ∫ t in (0:ℝ)..1, f t *
    W.planar (trail L.i z x (translated y v t) L.e L.j) h p T *
    V.planar (trail M.i z (translated y v t) w M.e M.j) h q T

lemma product_eq (L M : Reflection N) (W V : Slab) (z : space N) (x y w v : Plane)
    (p q : ℝ) (f : ℝ → ℂ) (T h : ℝ) :
    product L M W V z x y w v p q f T h =
      lineTest W V v (fun _ => f) T h (pair L M z x y w p q) := by
  unfold product lineTest
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [pair,p₁,p₂,trail]
  rw [Shear.Path.iso_reverse,← (Shear.Path.iso z (imageWord L.i L.e L.j)).dist_eq
    ((Shear.Path.iso z (imageWord L.i L.e L.j))⁻¹ (translated y v t)) x]
  have h₁ : ∀ (e : Plane ≃ᵢ Plane) (a : Plane), e (e⁻¹ a) = a := fun e => e.apply_symm_apply
  rw [h₁,dist_comm _ (translated y v t)]

abbrev Data (N : ℕ) := space N × Plane × Plane × Plane × ℝ × ℝ

def focus (L M : Reflection N) (a : Data N) : Foci :=
  pair L M a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2

lemma continuous_focus (hn : 3 ≤ N) (L M : Reflection N) (x y w : Plane) (p q : ℝ) :
    ContinuousAt (focus L M) (0,x,y,w,p,q) := by
  have h₁ := (iso_joint hn y x (imageWord L.i L.e L.j)).continuousAt.comp
    (f:=fun a : Data N => (a.1,a.2.2.1,a.2.1)) (x:=(0,x,y,w,p,q)) (by fun_prop)
  have h₂ := (iso_joint hn y w (imageWord M.i M.e M.j).reverse).continuousAt.comp
    (f:=fun a : Data N => (a.1,a.2.2.1,a.2.2.2.1)) (x:=(0,x,y,w,p,q)) (by fun_prop)
  exact (show ContinuousAt (fun a : Data N => a.2.2.1) (0,x,y,w,p,q) by fun_prop).prodMk
    (h₁.prodMk (h₂.prodMk (show ContinuousAt (fun a : Data N => a.2.2.2.2)
      (0,x,y,w,p,q) by fun_prop)))

theorem translate (hn : 3 ≤ N) (L M : Reflection N) {x y w v : Plane} {p q : ℝ}
    (hg : Good v (pair L M 0 x y w p q)) :
    ∃ d ε : ℝ, 0 < d ∧ 0 < ε ∧ ∀ W V : Slab,
      ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → (∀ t ∈ ({0,1} : Set ℝ), f =ᶠ[𝓝 t] fun _ => 0) →
      ∀ (T : ℝ) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ z ∈ Metric.closedBall (0:space N) ε, ∀ x' ∈ Metric.closedBall x ε,
      ∀ y' ∈ Metric.closedBall y ε, ∀ w' ∈ Metric.closedBall w ε,
      ∀ p' ∈ Metric.closedBall p ε, ∀ q' ∈ Metric.closedBall q ε,
        ‖product L M W V z x' y' w' (d • v) p' q' f T h‖ ≤ C*h^k := by
  obtain ⟨d,hd,he⟩ := line_pass hg
  obtain ⟨ε,hε,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((continuous_focus hn L M x y w p q).tendsto (Metric.closedBall_mem_nhds _ hd))
  refine ⟨d,ε,hd,hε,fun W V f hf hf₀ T k => ?_⟩
  obtain ⟨C,hC,hc⟩ := he W V (fun _ => f)
    (fun a _ => hf.contDiffAt.comp a (f:=Prod.snd) contDiffAt_snd)
    (fun _ _ => hf₀) T k
  refine ⟨C,hC,fun h hh z hz a ha b hb c hc' r hr s hs => ?_⟩
  rw [product_eq]
  apply hc h hh
  apply hu (a:=(z,a,b,c,r,s))
  simp only [Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨hz,ha,hb,hc',hr,hs⟩

end Reflection

end Polygon.Transfer.NormalForm.Sectors
