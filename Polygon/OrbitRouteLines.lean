import Polygon.OrbitRouteStationary

/-! # Concatenation of straight developments across stationary samples -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set Filter Topology OrbitMark Transfer.Ray Angular
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p q y u v d : Plane} {s t : ℝ} {w l : List (Fin n)}

def Straight (z : space n) (w : List (Fin n)) (p v q u : Plane) (t : ℝ) : Prop :=
  ∀ r : ℝ, Path.iso z w (line q u r) = line p v (t+r)

lemma Straight.concat (h : Straight z w p v q u t) (h' : Straight z l q u y d s) :
    Straight z (w ++ l) p v y d (t+s) := by
  intro r
  rw [Path.iso_append,add_assoc]
  change Path.iso z w (Path.iso z l _) = _
  rw [h' r,h]

lemma iso_diff (z : space n) (w : List (Fin n)) (x y : Plane) (s : ℝ) :
    Path.iso z w (line x (x-y) s) =
      line (Path.iso z w x) (Path.iso z w x - Path.iso z w y) s := by
  induction w with
  | nil => rfl
  | cons i l ih =>
    have he (x y : Plane) : reflect z i (x-y) = reflectSide i z x - reflectSide i z y := by
      have hx := reflect_line i z y (x-y) 1
      rw [line,one_smul,add_sub_cancel,line,one_smul] at hx
      rw [hx,add_sub_cancel_left]
    change reflectSide i z (Path.iso z l _) =
      line (reflectSide i z (Path.iso z l _))
        (reflectSide i z (Path.iso z l _) - reflectSide i z (Path.iso z l _)) _
    rw [ih,reflect_line,he]

lemma reverse_length (z : space n) (w : List (Fin n)) (p q : Plane) :
    ‖q - Path.iso z w.reverse p‖ = ‖Path.iso z w q - p‖ := by
  rw [←dist_eq_norm,←dist_eq_norm,Path.iso_reverse,
    ← (Path.iso z w).dist_eq q ((Path.iso z w)⁻¹ p)]
  simp

theorem Straight.segment (z : space n) (w : List (Fin n)) (p q : Plane) :
    Straight z w p (unitDir (Path.iso z w q - p))
      q (unitDir (q - Path.iso z w.reverse p)) (dist (Path.iso z w q) p) := by
  intro s
  let a := Path.iso z w.reverse p
  let d := Path.iso z w q - p
  have he : Path.iso z w a = p := by simp [a,Path.iso_reverse]
  have hv : ‖q-a‖ = ‖d‖ := reverse_length z w p q
  change Path.iso z w (line q (unitDir (q-a)) s) = _
  rw [show line q (unitDir (q-a)) s = line q (q-a) (s*‖q-a‖⁻¹) by
    rw [unitDir,line,line,smul_smul],iso_diff,he,hv,dist_eq_norm]
  change line (Path.iso z w q) d (s*‖d‖⁻¹) = line p (unitDir d) (‖d‖+s)
  rw [line,line,add_smul,Angular.radial,unitDir,smul_smul]
  unfold d
  abel

lemma Straight.endpoint (h : Straight z w p v q u t) :
    Path.iso z w q = line p v t := by
  simpa only [line,zero_smul,add_zero] using h 0

lemma Straight.length (h : Straight z w p v q u t) (ht : 0 ≤ t) (hv : ‖v‖ = 1) :
    dist (Path.iso z w q) p = t := by
  rw [h.endpoint,dist_eq_norm,line,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht,hv,mul_one]

theorem CriticalAt.seam {a b : Plane} (h : CriticalAt K (broken a b) p)
    (H : Arena z K) (G : Tail.Fan.NormalData K z)
    (ha : p ≠ a) (hb : p ≠ b) (hp : p ∈ K.pts) (hne : ∀ j, p ≠ point j z) :
    ∃ w : List (Fin n), w.length ≤ 1 ∧
      Straight z w p (unitDir (p-a)) p (unitDir (b-p)) 0 := by
  rcases h.continuation H G ha hb hp hne with ht|⟨i,hi,ht⟩
  · refine ⟨[],by simp,?_⟩
    intro r
    rw [zero_add,ht]
    rfl
  refine ⟨[i],by simp,?_⟩
  intro r
  rw [zero_add,ht]
  change reflectSide i z (line p (unitDir (b-p)) r) = _
  rw [reflect_line,reflect_fixed hi]

end Polygon.Transfer.Shear.Billiard
