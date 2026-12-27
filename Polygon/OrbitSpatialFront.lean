import Polygon.OrbitRouteCases
import Polygon.OrbitSpatialMovingBox
import Polygon.OrbitWordParamConeGrazingSheets

/-! # A time window excluding both sheets, including grazing directions -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ}

/-- Uniformity is imposed on pairs in the physical frame. The azimuth itself
need not vary continuously at a tip. -/
def Screen (δ : ℝ) (x y : Plane) (T : ℝ) :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Bool → Set Rays,
    (∀ᶠ a : Pair in 𝓝 (δ,x,y), ∀ e, physicalRays a.1 a.2.1 a.2.2 e ∈ U e) ∧
    ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ → W.Rapid U

lemma obtuse_zero (hn : 5 ≤ N) (i : Fin N) : Tail.Fan.delta (0:space N) i < π/2 := by
  rw [delta_zero (by omega),CornerRate.turn,div_lt_iff₀ (by positivity : (0:ℝ) < N)]
  have h : (5:ℝ) ≤ N := by exact_mod_cast hn
  nlinarith [Real.pi_pos]

theorem screen_away (hn : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx : x ∈ K.pts) (hy : y ∈ K.pts) (hm : ¬ frontTime 0 i x y T) :
    Screen (Tail.Fan.delta (0:space N) i) (centerFrame 0 i x) (centerFrame 0 i y) T := by
  have h₁ := frame_nonzero (0:space N) i (x:=x) (fun h => hm (.inl h))
  have h₂ := frame_nonzero (0:space N) i (x:=y) (fun h => hm (.inr (.inl h)))
  obtain ⟨ρ,hρ,U,hU,hh⟩ := grazing_sheets
    (fun _ => sub_pos.mpr (G.gap i).2) (fun _ => sub_lt_self π (G.gap i).1)
    (fun _ => norm_pos_iff.mpr h₁) (fun _ => norm_pos_iff.mpr h₂)
    (misses_front G i (obtuse_zero hn i) hx hy hm)
  exact ⟨ρ,hρ,U,eventually_all.mpr fun e =>
    (rays_cont e h₁ h₂ _).tendsto (hU e),hh⟩

end Polygon.Transfer.NormalForm.Sectors
