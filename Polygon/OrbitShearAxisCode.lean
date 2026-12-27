import Polygon.OrbitShearAxisMerge
import Polygon.OrbitShearAxisStep

/-! Encoding a straight segment by reversing successive inverse
twists. The terminal data are just chord multiplicities. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression
local notation "dev" => Compression.develop
variable {n : ℕ}

def v (w : Compression.Chain n) := vector w.scalar.val w.blocks

def Encoded (n : ℕ) (x y : ℝ) : Prop :=
  ∃ w : Compression.Chain n, x = sin (π/n)*v w 1 ∧ y = v w 0+cos (π/n)*v w 1

def Vertical (n : ℕ) (y : ℝ) : Prop :=
  ∃ m : ℕ → ℕ, y = ∑ j ∈ Finset.Ico 1 n, (m j : ℝ)*Unfolding.chord (π/n) j

lemma terminal (hn : 5 ≤ n) {y : ℝ} (hy : Vertical n y) : Encoded n 0 y := by
  obtain ⟨m,hm⟩ := hy
  let w : Compression.Chain n := ⟨[],by simp,Finset.Ico 1 n,fun _ hj => Finset.mem_Ico.mp hj,m⟩
  have he : w.scalar.val = y := by
    change (Unfolding.ground n).subtype
      (∑ j ∈ Finset.Ico 1 n, (m j : Unfolding.ground n)*u n j) = y
    simp only [map_sum,map_mul,map_natCast,Subfield.subtype_apply,u_val hn,hm]
  refine ⟨w, ?_⟩
  simp [v,vector,he,show w.blocks = [] by rfl,Compression.develop]

lemma with_block (w : Compression.Chain n) (b : Block n) :
    ∃ z : Compression.Chain n, ∀ i,
      v z i = (b.matrix i 0).val*v w 0 + (b.matrix i 1).val*v w 1 := by
  obtain ⟨l,hr,he⟩ := prepend b w.blocks w.reduced
  let z := { w with blocks := l, reduced := hr }
  refine ⟨z, fun i => ?_⟩
  change w.scalar.val * (dev l i 0).val = _
  rw [he,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [v,vector,Subfield.coe_add,Subfield.coe_mul]
  ring

lemma reverse_step (hn : 5 ≤ n) {j : ℕ} (hj : j ≤ n-2) {x y : ℝ}
    (h : Encoded n (rotX n j x (y-Twist.c n*x)) (rotY n j x (y-Twist.c n*x))) :
    Encoded n x y := by
  obtain ⟨w,hx,hy⟩ := h
  obtain ⟨b,ha,hb,hc,hd⟩ := elementary hn hj
  obtain ⟨z,hz⟩ := with_block w b
  refine ⟨z,?_⟩
  rw [hz 1,hz 0,ha,hb,hc,hd]
  exact undo hn j x y (v w 0) (v w 1) hx hy

lemma length_identity (hn : 5 ≤ n) {x y : ℝ} (w : Compression.Chain n)
    (hx : x = sin (π/n)*v w 1) (hy : y = v w 0+cos (π/n)*v w 1) :
    w.square.val = x^2+y^2 := by
  rw [hx,hy,square hn w 0,sub_zero]
  unfold v
  linear_combination -(vector w.scalar.val w.blocks 1)^2 * sin_sq_add_cos_sq (π/n)

end Polygon.Transfer.Shear.Axis
