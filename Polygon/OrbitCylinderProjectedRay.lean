import Polygon.OrbitCylinderInverseSteps

/-! # Returning to the physical sector after untwisting a candidate -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Axis Billiard Closing
variable {n a : ℕ} [NeZero n] {K : Body}

def cellWall (j : Fin (n-2)) (s : Bool) :=
  (if s then j.val + 1 else j.val : ℕ) * (π/n)

def oriented (s : Bool) (t : ℝ) := if s then t else -t

omit [NeZero n] in
lemma cell_split (j : Fin (n-2)) (s : Bool) (t : ℝ) :
    cellAngle (n:=n) t j s = cellWall (n:=n) j s + oriented s t := by
  cases s <;> simp [cellWall,oriented,cellAngle,sub_eq_add_neg]

omit [NeZero n] in
lemma wall_range (hn : 5 ≤ n) (j : Fin (n-2)) (s : Bool) :
    cellWall (n:=n) j s ∈ Set.Icc (0:ℝ) (wedge n) := by
  let k := if s then j.val+1 else j.val
  have hk : k+2 ≤ n := by unfold k; split <;> omega
  have he := mul_le_mul_of_nonneg_right
    (show (k:ℝ)+2 ≤ n by exact_mod_cast hk) (show 0 ≤ π/n by positivity)
  have hh : (n:ℝ)*(π/n) = π := by field_simp
  rw [wedge,mul_div_assoc]
  change 0 ≤ (k:ℝ)*(π/n) ∧ (k:ℝ)*(π/n) ≤ _
  exact ⟨by positivity,by linarith⟩

/-- The endpoint on the metric double can be a boundary edge or
a physical trajectory. No restriction is placed on its length. -/
def Projected (n : ℕ) [NeZero n] (K : Body) (u r : ℝ) : Prop :=
  (r = 1 ∧ (SameProng (wedge n) u 0 ∨ SameProng (wedge n) u (wedge n))) ∨
  ∃ M : Leg n, Trajectory K M 0 ∧ M.length 0 = r ∧ SameProng (wedge n) u (bearing M)

lemma Projected.base (hn : 5 ≤ n) (hK : Regular n K) {c : Bool} {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) (wedge n)) (h : Projected n K u (q n c)) :
    BaseRay n K c u := by
  have hw : 0 < wedge n := by
    rw [wedge,mul_div_assoc]
    have hh : (n:ℝ)*(π/n) = π := by field_simp
    have h₁ : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    linarith [mul_lt_mul_of_pos_right h₁ (show 0 < π/n by positivity)]
  rcases h with ⟨he,hr⟩|⟨M,hm,hl,hr⟩
  · left
    constructor
    · cases c
      · rfl
      · have hl : π/n < π/3 := div_lt_div_of_pos_left pi_pos (by norm_num)
          (show (3:ℝ) < n by exact_mod_cast (show 3 < n by omega))
        have hh := cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/n)
          (by linarith [pi_pos] : π/3 ≤ π) hl
        rw [cos_pi_div_three] at hh
        change 2*cos (π/n) = 1 at he
        linarith
    · exact hr.imp (SameProng.unique hw hu ⟨le_rfl,hw.le⟩)
        (SameProng.unique hw hu ⟨hw.le,le_rfl⟩)
  · have hm' : bearing M ∈ Set.Icc (0:ℝ) (wedge n) := by
      rw [wedge,mul_div_assoc]
      exact ⟨InnerProductGeometry.angle_nonneg ..,by linarith [bearing_upper hn hK hm]⟩
    exact .inr ⟨M,hm,hl,(hr.unique hw hu hm').symm⟩

end Polygon.Transfer.Shear
