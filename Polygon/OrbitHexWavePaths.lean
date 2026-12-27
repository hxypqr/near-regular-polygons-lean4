import Polygon.OrbitHexWaveTrace
import Polygon.OrbitHexPhysicalDistinct
import Polygon.OrbitWordPrincipal

/-! The two triangular paths, before taking the degree-dependent
phase projection. The factor two comes from the two orientations. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Finset MeasureTheory OrbitMark Transfer Physical

variable {b : ℕ} (hb : 0 < b) (C : Cutoff)

/-- Uncancelled radial and normal Hessian factors at one interior cut. -/
def patch (o : Bool) (s : Fin 3 → ℝ) (v : ℝ) : ℂ :=
  ∫ ρ, (C.chi 3 ρ * ∑ η, (circuit hb o).principal s η ρ) • phase (ρ*v)

lemma patch_eq (o : Bool) {s : Fin 3 → ℝ} (hs : (circuit hb o).Cuts s) (v : ℝ) :
    patch hb C o s v = (circuit hb o).W • profile C v := by
  rw [patch,profile,← integral_smul]
  apply integral_congr_ae
  filter_upwards with ρ
  rw [(circuit hb o).principal_eq hs C ρ,mul_smul]

def delay (o : Bool) (g : Physical.Group) (h : ℝ) (y : space 6) : ℝ :=
  (totalLength (legs hb o) (action 6 g⁻¹ (h • y)) - baseLength b) / h

def paths (h : ℝ) (y : space 6) : ℂ :=
  ∑ o : Bool, ∑ g : Physical.Group, (2:ℝ) •
    ((circuit hb o).W • profile C (delay hb o g h y))

lemma path_integral (cuts : Bool → Physical.Group → Fin 3 → ℝ)
    (hc : ∀ o g, (circuit hb o).Cuts (cuts o g)) (h : ℝ) (y : space 6) :
    paths hb C h y = ∑ o : Bool, ∑ g : Physical.Group, (2:ℝ) •
      patch hb C o (cuts o g) (delay hb o g h y) := by
  simp only [paths,patch_eq hb C _ (hc _ _)]

def routed (h : ℝ) (y : space 6) (i : Fin 48) : ℂ :=
  (family hb).W i • profile C (((family hb).length i (h • y) - (family hb).L) / h)

lemma orientations (h : ℝ) (y : space 6) :
    paths hb C h y = ∑ i, routed hb C h y i := by
  rw [← Equiv.sum_comp order48.symm,Fintype.sum_prod_type,paths]
  apply sum_congr rfl
  intro o _
  rw [← Equiv.sum_comp direction.symm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro g _
  simp only [Fintype.sum_bool,routed,CircuitFamily.W,CircuitFamily.length,family_eq,
    oriented_weight,oriented_length,Equiv.apply_symm_apply,two_smul]
  rfl

theorem projection (d : ℕ) (x : space 6) (h s : ℝ) :
    projected (baseLength b) d (prefactor (baseLength b) * paths hb C h (s • x)) =
      (family hb).leading C d x h s := by
  rw [projected_main (show 0 < baseLength b from (family hb).pos),orientations,map_sum,
    CircuitFamily.leading_eq,travelling]
  apply sum_congr rfl
  intro i _
  rw [routed,map_smul,observe_profile,smul_eq_mul]
  rfl

end Polygon.Hexagon.Packet
